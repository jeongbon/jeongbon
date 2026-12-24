#!/usr/bin/perl
# cap.pl SECONDS cmd... : 명령과 그 자식 전부를 SECONDS 뒤, 또는 메모리가 CAPMEM_GB(기본 6)를 넘으면 끝낸다
# 리눅스에서는 제 메모리(RssAnon, RssShmem)만 더하고, 여럿이 함께 읽는 파일(.olean)은 가장 큰 것 하나만 센다. 맥에서는 RSS의 합이다.
use POSIX ":sys_wait_h";
my $t = shift;
my $mem = ($ENV{CAPMEM_GB} || 6) * 1024 * 1024;   # KB
my $pid = fork();
if ($pid == 0) { setpgrp(0, 0); open(STDIN, "<", "/dev/null"); exec @ARGV or die; }
my $end = time + $t;
while (1) {
  my $r = waitpid($pid, WNOHANG);
  if ($r == $pid) { exit($? >> 8); }
  if (time >= $end) { kill 'KILL', -$pid; print STDERR "cap: ${t}s 초과로 끝냄\n"; exit 124; }
  my $rss = 0;
  my $file = 0;
  for (`ps -A -o rss=,pgid=,pid=`) {
    my ($k, $g, $p) = split; next unless $g == $pid;
    if (open(my $f, "<", "/proc/$p/status")) {
      my %m; while (<$f>) { $m{$1} = $2 if /^Rss(Anon|File|Shmem):\s+(\d+)/; } close $f;
      if (defined $m{Anon}) { $rss += $m{Anon} + ($m{Shmem} || 0); $file = $m{File} if ($m{File} || 0) > $file; next; }
    }
    $rss += $k;
  }
  $rss += $file;
  if ($rss > $mem) { kill 'KILL', -$pid; printf STDERR "cap: 메모리 %.1fGB 초과로 끝냄\n", $rss/1048576; exit 125; }
  select(undef, undef, undef, 0.5);
}
