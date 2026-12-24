#!/usr/bin/perl
# cap.pl SECONDS cmd... : 명령과 그 자식 전부를 SECONDS 뒤, 또는 메모리(RSS 합)가 CAPMEM_GB(기본 6)를 넘으면 끝낸다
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
  for (`ps -A -o rss=,pgid=`) { my ($k, $g) = split; $rss += $k if $g == $pid; }
  if ($rss > $mem) { kill 'KILL', -$pid; printf STDERR "cap: 메모리 %.1fGB 초과로 끝냄\n", $rss/1048576; exit 125; }
  select(undef, undef, undef, 0.5);
}
