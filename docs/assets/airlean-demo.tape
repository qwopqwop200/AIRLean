Output docs/assets/airlean-demo.mp4

Set Shell "bash"
Set FontFamily "SF Mono"
Set FontSize 15
Set Width 1120
Set Height 580
Set Padding 22
Set Margin 0
Set WindowBar Colorful
Set BorderRadius 10
Set Theme "TokyoNight"
Set TypingSpeed 35ms
Set Framerate 30

Hide
Type 'export PATH="$PWD/.venv/bin:$HOME/.elan/bin:/opt/homebrew/bin:/usr/local/bin:$PATH"'
Enter
Type `export PS1='\[\e[38;5;113m\]$\[\e[0m\] '`
Enter
Type "rm -f out/recordings/check.jsonl* out/recordings/fixed.jsonl*"
Enter
Type "clear"
Enter
Sleep 500ms
Show

Sleep 500ms
Type "# 1. Native Lean 4 self-demo (buggy vs fixed kernel)"
Enter
Sleep 250ms
Type "airlean demo"
Enter
Sleep 2.2s

Type "# 2. Catch a missing-barrier MLX race (Metal Shader Validation misses this)"
Enter
Sleep 250ms
Type "airlean check -- python docs/examples/demo.py mlx-race"
Enter
Sleep 3.5s

Type "# 3. Re-run with the barrier added"
Enter
Sleep 250ms
Type "airlean check --out out/recordings/fixed.jsonl -- python docs/examples/demo.py mlx-race-fixed"
Enter
Sleep 3.2s

Type "# 4. Formally prove a Metal kernel against a spec"
Enter
Sleep 250ms
Type "airlean prove docs/examples/add.metal docs/examples/add.spec | python -m json.tool"
Enter
Sleep 3.5s

Hide
Type "rm -f out/recordings/check.jsonl* out/recordings/fixed.jsonl*"
Enter
