(* 정본 생성기: SpecTec IL → Lean (design.md 8.2)
   사용법: main.exe 출력.lean 명세파일.spectec ... *)

let () =
  let args = List.tl (Array.to_list Sys.argv) in
  match args with
  | out :: files when files <> [] ->
    (try
      let el = List.concat_map Frontend.Parse.parse_file files in
      let il, _ = Frontend.Elab.elab el in
      Il.Valid.valid il;
      let il = Middlend.Totalize.transform il in
      Il.Valid.valid il;
      let il = Middlend.Sideconditions.transform il in
      Il.Valid.valid il;
      (match Sys.getenv_opt "IL_DUMP" with
       | Some f -> Out_channel.with_open_text f (fun oc ->
           List.iter (fun d -> output_string oc (Il.Print.string_of_def d ^ "\n\n")) il)
       | None -> ());
      (match Sys.getenv_opt "DECODE_REPORT" with
       | Some _ -> Decode.report il; exit 0
       | None -> ());
      let bfile = Option.value (Sys.getenv_opt "BUILTINS") ~default:"Jeongbon/Trusted/Wasm/Builtin.lean.in" in
      if Sys.file_exists bfile then Lean.load_builtins bfile;
      let code = Lean.script il in
      Out_channel.with_open_text out (fun oc -> output_string oc code);
      (match Sys.getenv_opt "BASE_OUT" with
       | Some f -> Out_channel.with_open_text f (fun oc -> output_string oc (Lean.base_script ()))
       | None -> ())
    with Util.Error.Error (at, msg) ->
      prerr_endline (Util.Source.string_of_region at ^ ": " ^ msg);
      exit 1)
  | _ ->
    prerr_endline "사용법: main.exe 출력.lean 명세파일.spectec ...";
    exit 2
