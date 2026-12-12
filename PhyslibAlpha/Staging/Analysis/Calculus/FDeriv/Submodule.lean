module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Const

public section

open Filter Topology

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [ContinuousAdd E] [ContinuousSMul 𝕜 E]
  {F : Type*} [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
  [ContinuousAdd F] [ContinuousSMul 𝕜 F]
  {f : E → F} {f' : E →L[𝕜] F} {x : E} {S : Submodule 𝕜 F}

/-- If `f` has derivative `f'` within `s` at `x` and its increments `f y - f x` lie in the closed
subspace `S` for `y` near `x` within `s`, then `f'` maps the tangent cone of `s` at `x` into `S`. -/

theorem _root_.HasFDerivWithinAt.apply_mem_of_eventually_sub_mem {s : Set E} {v : E}
    (hf : HasFDerivWithinAt f f' s x) (hS : IsClosed (S : Set F))
    (hfS : ∀ᶠ y in 𝓝[s] x, f y - f x ∈ S) (hv : v ∈ tangentConeAt 𝕜 s x) : f' v ∈ S := by
  obtain ⟨_, l, _, c, d, hd₀, hds, hcd⟩ := exists_fun_of_mem_tangentConeAt hv
  have hd : Tendsto (fun n ↦ x + d n) l (𝓝[s] x) :=
    tendsto_nhdsWithin_iff.2 ⟨by simpa using tendsto_const_nhds.add hd₀, hds⟩
  refine hS.mem_of_tendsto (hf.lim hd₀ hds hcd) ?_
  filter_upwards [hd.eventually hfS] with n hn
  exact S.smul_mem (c n) hn

/-- If `f` has derivative `f'` at `x` and its increments `f y - f x` lie in the closed subspace `S`
for `y` near `x`, then `f'` takes values in `S`. -/

theorem _root_.HasFDerivAt.apply_mem_of_eventually_sub_mem (hf : HasFDerivAt f f' x)
    (hS : IsClosed (S : Set F)) (hfS : ∀ᶠ y in 𝓝 x, f y - f x ∈ S) (v : E) : f' v ∈ S :=
  (hf.hasFDerivWithinAt (s := Set.univ)).apply_mem_of_eventually_sub_mem hS
    (nhdsWithin_le_nhds hfS) (by simp)

end TauCeti
