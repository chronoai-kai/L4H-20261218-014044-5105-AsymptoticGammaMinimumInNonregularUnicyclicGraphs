# Bridge cuts and betweenness in unicyclic graphs

For a connected finite graph with bridge uv, deleting that bridge partitions the vertices into two sets. Let L and R be their sizes after excluding v. Every geodesic between vertices on opposite sides passes through v, giving betweenness at least L R. When v has degree two, any geodesic with v in its interior uses both incident edges. Its endpoints must then be on opposite sides, so betweenness is exactly L R. Lean proves both statements using the frozen unordered-pair definition.

This proves the bridge portion of the score comparison in the proposed unicyclic extremal argument. On the triangle with attached path 0–3–4, the bridge 3–4 leaves one vertex on the leaf side and three vertices other than 3 on the triangle side. The score at vertex 3 is 3. Using bridge 0–3 and measuring at 0 gives a lower bound of 4, which is attained in this example. The conjecture still needs the cycle contributions and the full comparison across eligible graphs. [Research discussion](https://github.com/lean4human/L4H-20261218-014044-5105-AsymptoticGammaMinimumInNonregularUnicyclicGraphs/issues/2) · [Mostafa, Problem 2](https://arxiv.org/pdf/2612.25511v1#page=13)

With the topic's dependencies built, run from the repository root.

~~~sh
topic_root="$PWD"
proof_dir="$topic_root/research/bridge-betweenness"
cd "$topic_root/lean/environment"
lake env sh -c 'export LEAN_PATH="$2:$LEAN_PATH"
  lean --trust=0 --root="$1" -o "$2/Target.olean" "$1/lean/targets/proposition/Target.lean" &&
  lean --trust=0 --root="$2" -o "$2/CutScore.olean" "$2/CutScore.lean" &&
  lean --trust=0 --root="$2" "$2/BridgeScore.lean"' sh "$topic_root" "$proof_dir"
~~~

Lean 4.35.0 reports propext, Classical.choice and Quot.sound for the audited declarations. Original contributions are licensed CC BY 4.0.
