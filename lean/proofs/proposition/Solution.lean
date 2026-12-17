import Target
import SerradillaOrbitProof

open SerradillaOrbit in
theorem wishpool_solution : wishpool_target_prop := by
  intro k _ g S fin hg hdom
  have hzero : 0 ∈ (S : Set ℕ) := S.zero_mem
  have hk : 1 ≤ k ∧ k ≤ g := ⟨hdom.1, hdom.2.1⟩
  obtain ⟨hpos, t⟩ := initial_plan fin hzero hg hk hdom
  exact ⟨hpos, t.length_eq, complete_iff t ⟨hzero, fun _ hx _ hy => S.add_mem hx hy, fin⟩ hg hk⟩
