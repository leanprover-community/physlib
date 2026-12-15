/-
Copyright (c) 2026 Gregory J. Loges. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Bornemann, Gregory J. Loges
-/
module

public import Physlib.Mathematics.InnerProductSpace.Submodule
public import Physlib.Mathematics.ForMathlib.LinearPMap
/-!

# Unbounded operators

## i. Overview

The appropriate mathematical objects for discussing operators in non-relativistic quantum mechanics
(NRQM) are partial linear maps (`LinearPMap`) between complex Hilbert spaces, `H →ₗ.[ℂ] H'`.

In this module we collect basic properties of operators on inner product spaces and Hilbert spaces.
Most operators of interest are densely defined, for which we introduce the property
`LinearPMap.HasDenseDomain` as a convenient short-hand.

An important class of operators in NRQM are those which are both densely defined and closable,
which we refer to as *unbounded*. When `H = H'` operators may also be *normal*, *symmetric*,
*self-adjoint* or *essentially self-adjoint*. For properties of these more narrow classes
of operators see their resepctive files in `Physlib/QuantumMechanics/Operators/`. For the spectral
theory of various types of operators see `Physlib/QuantumMechanics/Operators/SpectralTheory/`.

**Notes**

- Naming convention : Definitions of `LinearPMap`s for quantum mechanical unbounded operators should
    have a name of the form `[…]Operator` and notation should use calligraphic capital letters,
    *e.g.* `mulOperator μ f` (`𝓜 μ f`) for the multiplication operator associated with `f`.

## ii. Key results

- `HasDenseDomain` : An operator `U : H →ₗ.[ℂ] H'` has dense domain if `U.domain` is dense in `H`.
- `IsClosed.continuous_of_isClosed_domain` : The *closed graph theorem*: if `U` is a closed operator
  with a closed domain then it is continuous (equivalently, bounded).
- `Continuous.adjoint_domain_eq_top` : The adjoint of a continuous operator has full domain.
- `adjoint_antitone` : `U₁ ≤ U₂` implies `U₂† ≤ U₁†` provided either none or both of `U₁` and `U₂`
  are densely defined.
- `adjoint_add_le_add_adjoint` : The inequality `U₁† + U₂† ≤ (U₁ + U₂)†` when `U₁ + U₂` has
    dense domain.
- `adjoint_compRestricted_le_compRestricted_adjoint` : The inequality `U† ∘ᵣ V† ≤ (V ∘ᵣ U)†`
    when `V` and `V ∘ᵣ U` have dense domain.
- `inner_map_polarization` / `inner_map_polarization'` : Polarization identities for `LinearPMap`.

## iii. Table of contents

- A. HasDenseDomain
- B. Closures and closability
  - B.1. SMul / Neg
  - B.2. Domains
  - B.3. Zero / One
  - B.4. Add/sub continuous
  - B.5. Closed graph theorem
- C. Adjoints
  - C.1. Zero / One
  - C.2. Inequalities
  - C.3. Add/sub continuous
- D. Polarization identities
- E. Orthogonal subspaces

## iv. References

* Reed and Simon, Methods of Modern Mathematical Physics, Vol. I: Functional Analysis.
  [ref: Reed1972]
* Konrad Schmüdgen, Unbounded Self-Adjoint Operators on Hilbert Space. [ref: Schmudgen2012]
-/

@[expose] public section

namespace LinearPMap

open Submodule

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
  {T T₁ T₂ : H →ₗ.[ℂ] H} {U U₁ U₂ : H →ₗ.[ℂ] H'}

/-- A linear map `f : E →ₗ[𝕜] F` is continuous *if and only if*
  there exists `M > 0` s.t. `‖f x‖ ≤ M * ‖x‖` for all `x : E`.

  This is a (convenient) immediate consequence of
  `IsBoundedLinearMap.isLinearMap_and_continuous_iff_isBoundedLinearMap`. -/
lemma _root_.LinearMap.continuous_iff_bounded {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    {f : E →ₗ[𝕜] F} : Continuous f ↔ ∃ M, 0 < M ∧ ∀ x : E, ‖f x‖ ≤ M * ‖x‖ := by
  refine and_congr_right_iff.mp ?_ f.isLinear
  apply (IsBoundedLinearMap.isLinearMap_and_continuous_iff_isBoundedLinearMap f).trans
  exact isBoundedLinearMap_iff

/-!
## A. HasDenseDomain
-/

/-- An operator `U` has dense domain if `U.domain` is dense in `H`. -/
def HasDenseDomain (U : H →ₗ.[ℂ] H') : Prop := Dense (U.domain : Set H)

lemma hasDenseDomain_def : U.HasDenseDomain ↔ Dense (U.domain : Set H) := Iff.rfl

lemma HasDenseDomain.neg (h : U.HasDenseDomain) : (-U).HasDenseDomain := h

lemma HasDenseDomain.smul (h : U.HasDenseDomain) (c : ℂ) : (c • U).HasDenseDomain := h

lemma HasDenseDomain.add_of_le (h₁ : U₁.HasDenseDomain) (h_le : U₁.domain ≤ U₂.domain) :
    (U₁ + U₂).HasDenseDomain :=
  h₁.mono (by simp [h_le, add_domain])

lemma HasDenseDomain.sub_of_le (h₁ : U₁.HasDenseDomain) (h_le : U₁.domain ≤ U₂.domain) :
    (U₁ - U₂).HasDenseDomain :=
  h₁.mono (by simp [h_le, sub_domain])

lemma HasDenseDomain.sum_of_le
    {α : Type*} [Fintype α] {W : α → H →ₗ.[ℂ] H'}
    {E : Submodule ℂ H} (hE : Dense (E : Set H)) (h : ∀ a, E ≤ (W a).domain) :
    (sum W).HasDenseDomain :=
  hE.mono (by simp [sum_domain, h])

lemma HasDenseDomain.pow (h : T.HasDenseDomain) (h_range : ∀ x : T.domain, T x ∈ T.domain) (n : ℕ) :
    (T ^ n).HasDenseDomain := by
  apply h.mono
  induction n with
  | zero => simp
  | succ n ih => exact fun x hx ↦ mem_compRestricted_domain_iff.mpr ⟨hx, ih (h_range ⟨x, hx⟩)⟩

lemma pow_hasDenseDomain_of_le
    {n : ℕ} (h : (T ^ n).HasDenseDomain) {k : ℕ} (hle : k ≤ n) : (T ^ k).HasDenseDomain :=
  h.mono <| pow_sub_mul_pow T hle ▸ compRestricted_domain_le _ _

/-- The closure of a densely defined operator is densely defined. -/
lemma HasDenseDomain.closure (h : U.HasDenseDomain) : U.closure.HasDenseDomain :=
  h.mono U.le_closure.1

/-!
## B. Closures and closability
-/

/-- A closed operator is equal to its closure. -/
lemma IsClosed.closure_eq (h : U.IsClosed) : U.closure = U :=
  eq_of_eq_graph (h.isClosable.graph_closure_eq_closure_graph ▸ h.submodule_topologicalClosure_eq)

/-- A closable operator is closed *if and only if* it is equal to its closure. -/
lemma IsClosable.isClosed_iff (h : U.IsClosable) : U.IsClosed ↔ U.closure = U :=
  ⟨IsClosed.closure_eq, fun h' ↦ h' ▸ h.closure_isClosed⟩

open InnerProductSpaceSubmodule in
/-- An operator with a densely defined formal adjoint is closable. -/
lemma HasDenseDomain.isClosable_of_exists_dense_formalAdjoint [CompleteSpace H] [CompleteSpace H']
    (h : U.HasDenseDomain) (h_fadj : ∃ U' : H' →ₗ.[ℂ] H, U'.HasDenseDomain ∧ U'.IsFormalAdjoint U) :
    U.IsClosable := by
  have h_adj : U†.HasDenseDomain := by
    obtain ⟨U', hU', hU''⟩ := h_fadj
    exact hU'.mono (hU''.symm.le_adjoint h).1
  use U††
  ext
  rw [adjoint_graph_eq_graph_adjoint h_adj, adjoint_graph_eq_graph_adjoint h,
    mem_submodule_adjoint_adjoint_iff_mem_submoduleToLp_orthogonal_orthogonal,
    orthogonal_orthogonal_eq_closure, mem_submodule_iff_mem_submoduleToLp, submoduleToLp_closure]

/-- Continuous operators are closable. -/
lemma _root_.Continuous.isClosable (h : Continuous U) : U.IsClosable := by
  use U.graph.topologicalClosure.toLinearPMap
  refine (toLinearPMap_graph_eq _ fun x hx hx₁ ↦ ?_).symm
  obtain ⟨b, hb, hbx⟩ := mem_closure_iff_seq_limit.mp hx
  rw [nhds_prod_eq] at hbx
  refine norm_eq_zero.mp (tendsto_nhds_unique hbx.snd.norm ?_)
  obtain ⟨M, hM, h_bound⟩ := LinearMap.continuous_iff_bounded.mp h
  refine squeeze_zero (g := fun n ↦ M * ‖(b n).1‖) (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) ?_
  · obtain ⟨y, hy₁, hy₂⟩ := (mem_graph_iff _).mp (hb n)
    simp only [← hy₁, ← hy₂]
    exact h_bound y
  · exact mul_zero M ▸ (norm_eq_zero.mpr hx₁) ▸ hbx.fst.norm.const_mul M

/-- Constant operators (any domain) are closable. -/
lemma isClosable_of_isConst (h : Function.IsConst U) : U.IsClosable :=
  (continuous_of_const h).isClosable

/-!
### B.1. SMul / Neg
-/

/-- Closability is preserved under scalar multiplication. -/
@[aesop safe apply]
lemma IsClosable.smul (h : U.IsClosable) (c : ℂ) : (c • U).IsClosable := by
  rcases eq_zero_or_neZero c with (rfl | hc)
  · exact isClosable_of_isConst fun _ _ ↦ by simp
  · use (c • U).graph.topologicalClosure.toLinearPMap
    refine (toLinearPMap_graph_eq _ fun x hx hx₁ ↦ ?_).symm
    rw [← smul_zero c, ← inv_smul_eq_iff₀ hc.ne]
    refine graph_fst_eq_zero_snd U.closure ?_ rfl
    rw [← h.graph_closure_eq_closure_graph]
    apply mem_closure_iff_seq_limit.mpr
    obtain ⟨b, hb, hb'⟩ := mem_closure_iff_seq_limit.mp hx
    use fun n ↦ ((b n).fst, c⁻¹ • (b n).snd)
    rw [nhds_prod_eq, Filter.tendsto_prod_iff'] at *
    refine ⟨fun n ↦ ?_, hx₁ ▸ hb'.1, hb'.2.const_smul c⁻¹⟩
    obtain ⟨u, hu, hu'⟩ := hb n
    simp only [coe_toAddSubmonoid, SetLike.mem_coe, mem_graph_iff, Subtype.exists, ← hu']
    exact ⟨u.1, u.1.2, rfl, ((inv_smul_eq_iff₀ hc.ne).mpr hu).symm⟩

lemma IsClosable.smul_iff {c : ℂ} (hc : c ≠ 0) : (c • U).IsClosable ↔ U.IsClosable :=
  ⟨fun h ↦ one_smul ℂ U ▸ inv_mul_cancel₀ hc ▸ smul_smul c⁻¹ c U ▸ h.smul c⁻¹, fun h ↦ h.smul c⟩

/-- Closability is preserved under negation. -/
@[aesop safe apply]
lemma IsClosable.neg (h : U.IsClosable) : (-U).IsClosable := by simpa using h.smul (-1)

variable (U) in
lemma closure_smul {c : ℂ} (hc : c ≠ 0) : (c • U).closure = c • U.closure := by
  by_cases h : U.IsClosable
  · apply eq_of_eq_graph
    ext ⟨x₁, x₂⟩
    simp only [← (h.smul c).graph_closure_eq_closure_graph, smul_graph, ← SetLike.mem_coe,
      topologicalClosure_coe, map_coe, LinearMap.prodMap_apply, LinearMap.id_coe, id_eq,
      LinearMap.smul_apply, mem_closure_iff_seq_limit, Set.mem_image, Prod.exists, nhds_prod_eq,
      Filter.tendsto_prod_iff', ← h.graph_closure_eq_closure_graph, Prod.mk.injEq,
      (eq_inv_smul_iff₀ hc).symm, exists_eq_right_right, exists_eq_right]
    constructor <;> intro ⟨b, hb, hb₁, hb₂⟩
    · refine ⟨fun n ↦ ⟨(b n).1, c⁻¹ • (b n).2⟩, fun n ↦ ?_, hb₁, hb₂.const_smul c⁻¹⟩
      obtain ⟨u, v, huv, huv'⟩ := hb n
      have hu := mem_domain_of_mem_graph huv
      use ⟨⟨u, hu⟩, v⟩
      simp [← huv', smul_smul, inv_mul_cancel₀ hc, (image_iff hu).mpr huv]
    · refine ⟨fun n ↦ ⟨(b n).1, c • (b n).2⟩, fun n ↦ ?_, hb₁, ?_⟩
      · obtain ⟨u, hu, hu'⟩ := hb n
        exact ⟨u.1, u.2, by simp_all, by simp [← hu']⟩
      · exact one_smul ℂ x₂ ▸ mul_inv_cancel₀ hc ▸ smul_smul c c⁻¹ x₂ ▸ hb₂.const_smul c
  · rw [closure_def' h, closure_def' <| (not_congr <| IsClosable.smul_iff hc).mpr h]

/-!
### B.2. Domains
-/

lemma closure_domain_le_domain_closure : U.closure.domain ≤ U.domain.closure := by
  by_cases h_cl : U.IsClosable
  · intro ψ hψ
    obtain ⟨φ, hψφ⟩ := h_cl.graph_closure_eq_closure_graph ▸ mem_domain_iff.mp hψ
    obtain ⟨b, hb, hb'⟩ := mem_closure_iff_seq_limit.mp hψφ
    refine mem_closure_iff_seq_limit.mpr
      ⟨fun n ↦ (b n).1, fun n ↦ ?_, (nhds_prod_eq (x := ψ) (y := φ) ▸ hb').fst⟩
    simp only [coe_toAddSubmonoid, SetLike.mem_coe, mem_graph_iff, Subtype.exists,
      exists_and_left, exists_eq_left] at hb
    exact (hb n).choose
  · simp [closure_def' h_cl, closure_le.mp]

/-- A strengthening of `closure_domain_le_domain_closure` for continuous operators. -/
lemma _root_.Continuous.closure_domain_eq_domain_closure [CompleteSpace H'] (h : Continuous U) :
    U.closure.domain = U.domain.closure := by
  refine eq_of_le_of_ge U.closure_domain_le_domain_closure fun x hx ↦ ?_
  obtain ⟨M, hM, h_bound⟩ := LinearMap.continuous_iff_bounded.mp h
  obtain ⟨b, hb, hb'⟩ := mem_closure_iff_seq_limit.mp hx
  simp only [coe_toAddSubmonoid, SetLike.mem_coe] at hb
  let Ub : ℕ → H' := fun n ↦ U ⟨b n, hb n⟩
  have hCS : CauchySeq Ub := by
    refine Metric.cauchySeq_iff'.mpr fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.mp hb'.cauchySeq (M⁻¹ * ε) (by positivity)
    refine ⟨N, fun n hn ↦ ?_⟩
    refine lt_of_le_of_lt ?_ ((lt_inv_mul_iff₀ hM).mp (hN n hn))
    calc
      _ = ‖Ub n - Ub N‖ := dist_eq_norm _ _
      _ = ‖U (⟨b n, hb n⟩ - ⟨b N, hb N⟩)‖ := by simp [Ub, map_sub]
      _ ≤ M * ‖b n - b N‖ := h_bound _
      _ = M * dist (b n) (b N) := by rw [dist_eq_norm]
  obtain ⟨y, hy⟩ := CompleteSpace.complete hCS
  apply mem_domain_iff.mpr
  rw [← h.isClosable.graph_closure_eq_closure_graph]
  use y
  refine mem_closure_iff_seq_limit.mpr ⟨fun n ↦ (b n, Ub n), fun n ↦ ?_, ?_⟩
  · simp [hb n, Ub]
  · rw [nhds_prod_eq]
    exact Filter.Tendsto.prodMk hb' hy

/-- An operator is densely defined *if and only if* its closure is. -/
lemma hasDenseDomain_iff_closure_hasDenseDomain : U.HasDenseDomain ↔ U.closure.HasDenseDomain :=
  ⟨HasDenseDomain.closure, fun h ↦ dense_closure.mp (h.mono U.closure_domain_le_domain_closure)⟩

/-- A continuous operator is closed *if and only if* its domain is closed. -/
lemma _root_.Continuous.isClosed_iff_isClosed_domain [CompleteSpace H'] (h : Continuous U) :
    U.IsClosed ↔ _root_.IsClosed (U.domain : Set H) := by
  rw [h.isClosable.isClosed_iff]
  have h_domain := h.closure_domain_eq_domain_closure
  constructor <;> intro hcl
  · exact hcl ▸ h_domain ▸ isClosed_closure
  · refine (eq_of_le_of_domain_eq U.le_closure ?_).symm
    exact h_domain ▸ hcl.submodule_topologicalClosure_eq.symm

/-!
### B.3. Zero / One
-/

/-- The zero operator (domain `⊤`) is closable. -/
lemma IsClosable.zero : (0 : H →ₗ.[ℂ] H').IsClosable := isClosable_of_isConst fun _ _ ↦ rfl

/-- The zero operator (domain `⊤`) is closed. -/
lemma IsClosed.zero [CompleteSpace H'] : (0 : H →ₗ.[ℂ] H').IsClosed :=
  (continuous_of_const fun _ _ ↦ rfl).isClosed_iff_isClosed_domain.mpr isClosed_univ

@[simp]
lemma closure_zero_eq [CompleteSpace H'] : (0 : H →ₗ.[ℂ] H').closure = 0 := IsClosed.zero.closure_eq

/-- The identity operator (domain `⊤`) is closable. -/
lemma IsClosable.one : (1 : H →ₗ.[ℂ] H).IsClosable := continuous_subtype_val.isClosable

/-- The identity operator (domain `⊤`) is closed. -/
lemma IsClosed.one [CompleteSpace H] : (1 : H →ₗ.[ℂ] H).IsClosed :=
  (Continuous.isClosed_iff_isClosed_domain <| by fun_prop).mpr isClosed_univ

@[simp]
lemma closure_one_eq [CompleteSpace H] : (1 : H →ₗ.[ℂ] H).closure = 1 := IsClosed.one.closure_eq

/-!
### B.4. Add/sub continuous
-/

/-- Closability is preserved upon adding a continuous operator. -/
lemma IsClosable.add_continuous
    (h₁ : U₁.IsClosable) (h₂ : Continuous U₂) (h : U₁.domain ≤ U₂.domain) :
    (U₁ + U₂).IsClosable := by
  use (U₁ + U₂).graph.topologicalClosure.toLinearPMap
  refine (toLinearPMap_graph_eq _ fun ⟨x₁, x₂⟩ hx hx₁ ↦ ?_).symm
  subst hx₁
  refine graph_fst_eq_zero_snd U₁.closure ?_ rfl
  rw [← h₁.graph_closure_eq_closure_graph]
  apply mem_closure_iff_seq_limit.mpr
  obtain ⟨b, hb, hbx⟩ := mem_closure_iff_seq_limit.mp hx
  simp only [coe_toAddSubmonoid, SetLike.mem_coe, mem_graph_iff, add_domain, add_apply,
    Subtype.exists, exists_and_left, exists_eq_left, nhds_prod_eq] at *
  refine ⟨fun n ↦ ((b n).1, (b n).2 - U₂ ⟨(b n).1, h (hb n).choose.1⟩), fun n ↦ ?_, ?_⟩
  · exact ⟨(hb n).choose.1, eq_sub_of_add_eq (hb n).choose_spec⟩
  · refine Filter.Tendsto.prodMk hbx.fst ?_
    refine sub_zero x₂ ▸ hbx.snd.sub ?_
    exact map_zero U₂ ▸ (h₂.tendsto 0).comp (tendsto_subtype_rng.mpr hbx.fst)

/-- Closability is preserved upon subtracting a continuous operator. -/
lemma IsClosable.sub_continuous
    (h₁ : U₁.IsClosable) (h₂ : Continuous U₂) (h : U₁.domain ≤ U₂.domain) : (U₁ - U₂).IsClosable :=
  sub_eq_add_neg U₁ U₂ ▸ h₁.add_continuous h₂.neg h

/-- Closedness is preserved upon adding a continuous operator. -/
lemma IsClosed.add_continuous [CompleteSpace H']
    (h₁ : U₁.IsClosed) (h₂ : Continuous U₂) (h : U₁.domain ≤ U₂.domain) : (U₁ + U₂).IsClosed := by
  have hcl : (U₁ + U₂).IsClosable := h₁.isClosable.add_continuous h₂ h
  refine hcl.isClosed_iff.mpr (eq_of_le_of_ge (le_of_le_graph ?_) (U₁ + U₂).le_closure)
  rw [← hcl.graph_closure_eq_closure_graph]
  intro ⟨x₁, x₂⟩ hx
  obtain ⟨b, hb, hbx⟩ := mem_closure_iff_seq_limit.mp hx
  simp only [coe_toAddSubmonoid, SetLike.mem_coe, mem_graph_iff, Subtype.exists, exists_and_left,
    exists_eq_left, add_domain, inf_of_le_left h] at hb
  rw [nhds_prod_eq] at hbx
  have hb₁U₂ : ∀ n, (b n).1 ∈ U₂.domain := fun n ↦ h (hb n).choose
  have hCS : CauchySeq fun n ↦ U₂ ⟨(b n).1, hb₁U₂ n⟩ := by
    obtain ⟨M, hM, h_bound⟩ := LinearMap.continuous_iff_bounded.mp h₂
    refine Metric.cauchySeq_iff'.mpr fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.mp hbx.fst.cauchySeq (M⁻¹ * ε) (by positivity)
    refine ⟨N, fun n hn ↦ ?_⟩
    calc
      _ = ‖U₂ (⟨(b n).1, hb₁U₂ n⟩ - ⟨(b N).1, hb₁U₂ N⟩)‖ := by rw [map_sub, dist_eq_norm]
      _ ≤ M * ‖(b n).1 - (b N).1‖ := h_bound _
      _ < ε := dist_eq_norm (b n).1 (b N).1 ▸ (lt_inv_mul_iff₀ hM).mp (hN n hn)
  obtain ⟨y, hy⟩ := CompleteSpace.complete hCS
  have hU₁ : (x₁, x₂ - y) ∈ U₁.graph := by
    rw [← h₁.closure_eq, ← h₁.isClosable.graph_closure_eq_closure_graph]
    apply mem_closure_iff_seq_limit.mpr
    refine ⟨fun n ↦ ((b n).1, (b n).2 - U₂ ⟨(b n).1, hb₁U₂ n⟩), fun n ↦ ?_, ?_⟩
    · simp_all [add_apply, eq_sub_iff_add_eq]
    · rw [nhds_prod_eq]
      exact hbx.fst.prodMk (hbx.snd.sub hy)
  have hx₁ : x₁ ∈ U₁.domain := mem_domain_of_mem_graph hU₁
  have hU₂y : U₂ ⟨x₁, h hx₁⟩ = y := by
    refine tendsto_nhds_unique ((h₂.tendsto ⟨x₁, h hx₁⟩).comp ?_) (Filter.tendsto_map'_iff.mp hy)
    exact tendsto_subtype_rng.mpr hbx.fst
  simp_all [add_domain, add_apply]

/-- Closedness is preserved upon subtracting a continuous operator. -/
lemma IsClosed.sub_continuous [CompleteSpace H']
    (h₁ : U₁.IsClosed) (h₂ : Continuous U₂) (h : U₁.domain ≤ U₂.domain) : (U₁ - U₂).IsClosed :=
  sub_eq_add_neg U₁ U₂ ▸ h₁.add_continuous h₂.neg h

/-!
### B.5. Closed graph theorem
-/

/-- The graph of a closed operator `U` is a closed submodule of `U.domain × H'`. -/
lemma IsClosed.isClosed_toFun_graph (hU : U.IsClosed) :
    _root_.IsClosed (U.toFun.graph : Set (U.domain × H')) := by
  refine isClosed_of_closure_subset fun ⟨x₁, x₂⟩ hx ↦ ?_
  simp only [SetLike.mem_coe, LinearMap.mem_graph_iff, toFun_eq_coe]
  suffices (↑x₁, x₂) ∈ U.graph.topologicalClosure by
    simp_all [hU.isClosable.graph_closure_eq_closure_graph, hU.closure_eq]
  obtain ⟨b, hb, hbx⟩ := mem_closure_iff_seq_limit.mp hx
  apply mem_closure_iff_seq_limit.mpr
  rw [nhds_prod_eq] at *
  refine ⟨fun n ↦ ((b n).1, (b n).2), by simp_all, (tendsto_subtype_rng.mp hbx.fst).prodMk hbx.snd⟩

/-- The **closed graph theorem** for partial linear maps:
  a closed operator with closed domain is continuous.

  This follows immediately from `LinearMap.continuous_of_isClosed_graph`
  and the completeness of `H` and `H'`. -/
lemma IsClosed.continuous_of_isClosed_domain [CompleteSpace H] [CompleteSpace H']
    (hU : U.IsClosed) (h : _root_.IsClosed (U.domain : Set H)) :
    Continuous U :=
  U.toFun.continuous_of_isClosed_graph hU.isClosed_toFun_graph

/-!
## C. Adjoints
-/

section Adjoint

open scoped ComplexConjugate InnerProductSpace

variable [CompleteSpace H]

variable (U) in
@[simp]
lemma adjoint_smul {c : ℂ} (hc : c ≠ 0) : (c • U)† = conj c • U† := by
  refine dExt ?_ fun x y hxy ↦ ?_
  · ext x
    change Continuous (fun w ↦ ⟪x, c • U w⟫_ℂ) ↔ Continuous (fun w ↦ ⟪x, U w⟫_ℂ)
    exact Iff.trans (by simp [inner_smul_right]) (continuous_const_smul_iff₀ hc)
  · by_cases h : U.HasDenseDomain
    · refine adjoint_apply_eq (smul_domain c U ▸ h) x fun w ↦ ?_
      simp [inner_smul_left, inner_smul_right, adjoint_isFormalAdjoint h y w, hxy]
    · simp [adjoint_apply_of_not_dense h y, adjoint_apply_of_not_dense (smul_domain c U ▸ h) x]

variable (U) in
@[simp]
lemma adjoint_neg : (-U)† = -U† := by simpa using U.adjoint_smul (c := -1)

@[simp]
lemma _root_.Continuous.adjoint_domain_eq_top (h : Continuous U) : U†.domain = ⊤ := by
  ext x
  simp only [mem_top, iff_true]
  exact (innerSL ℂ x).continuous.comp h

/-!
### C.1. Zero / One
-/

/-- The adjoint of a zero operator (any domain) is zero (domain `⊤`). -/
lemma adjoint_of_toFun_eq_zero (h_zero : ⇑U = 0) : U† = 0 := by
  refine dExt ?_ fun x y hxy ↦ ?_
  · ext
    simp only [zero_domain, mem_top, iff_true]
    exact (mem_adjoint_domain_iff _ _).mpr (continuous_of_const (by simp [h_zero]))
  · by_cases h : U.HasDenseDomain
    · exact adjoint_apply_eq h x (by simp [h_zero])
    · exact adjoint_apply_of_not_dense h x

@[simp]
lemma adjoint_zero : (0 : H →ₗ.[ℂ] H')† = 0 := adjoint_of_toFun_eq_zero rfl

@[simp]
lemma adjoint_one : (1 : H →ₗ.[ℂ] H)† = 1 := by
  ext x
  · simp only [one_domain, mem_top, iff_true]
    exact mem_adjoint_domain_of_exists _ ⟨x, fun _ ↦ rfl⟩
  · exact adjoint_apply_eq dense_univ _ fun _ ↦ rfl

/-!
### C.2. Inequalities
-/

lemma adjoint_antitone (h₁₂ : U₁.HasDenseDomain ∨ ¬U₂.HasDenseDomain) (h_le : U₁ ≤ U₂) :
    U₂† ≤ U₁† := by
  have h_agree : ∀ w : U₁.domain, U₁ w = U₂ ⟨w, h_le.1 w.2⟩ := fun w ↦ @h_le.2 w ⟨w, h_le.1 w.2⟩ rfl
  constructor
  · intro v
    let f₁ : U₁.domain → ℂ := fun w ↦ ⟪v, U₁ w⟫_ℂ
    let f₂ : U₂.domain → ℂ := fun w ↦ ⟪v, U₂ w⟫_ℂ
    change Continuous f₂ → Continuous f₁
    suffices f₁ = fun w : U₁.domain ↦ f₂ ⟨w, h_le.1 w.2⟩ by rw [this]; fun_prop
    simp [f₁, f₂, h_agree]
  · intro u v huv
    rcases h₁₂ with (h₁ | h₂)
    · have h₂ : U₂.HasDenseDomain := h₁.mono h_le.1
      refine (adjoint_apply_eq h₁ v fun w ↦ ?_).symm
      rw [adjoint_isFormalAdjoint h₂ u ⟨w, h_le.1 w.2⟩, h_agree, huv]
    · have h₁ : ¬U₁.HasDenseDomain := fun h ↦ h₂ (h.mono h_le.1)
      rw [adjoint_apply_of_not_dense h₁ v, adjoint_apply_of_not_dense h₂ u]

lemma adjoint_add_le_add_adjoint (h₁₂ : (U₁ + U₂).HasDenseDomain) : U₁† + U₂† ≤ (U₁ + U₂)† := by
  have h₁ : U₁.HasDenseDomain := h₁₂.mono Set.inter_subset_left
  have h₂ : U₂.HasDenseDomain := h₁₂.mono Set.inter_subset_right
  constructor
  · intro u hu
    refine mem_adjoint_domain_of_exists _ ⟨U₁† ⟨u, hu.1⟩ + U₂† ⟨u, hu.2⟩, fun x ↦ ?_⟩
    simp only [add_apply, inner_add_left, inner_add_right,
      adjoint_isFormalAdjoint h₁ ⟨u, hu.1⟩ ⟨x, x.2.1⟩,
      adjoint_isFormalAdjoint h₂ ⟨u, hu.2⟩ ⟨x, x.2.2⟩]
  · intro u v huv
    refine (adjoint_apply_eq h₁₂ _ fun w ↦ ?_).symm
    simp only [add_apply, inner_add_left, inner_add_right, ← huv,
      adjoint_isFormalAdjoint h₁ ⟨u, u.2.1⟩ ⟨w, w.2.1⟩,
      adjoint_isFormalAdjoint h₂ ⟨u, u.2.2⟩ ⟨w, w.2.2⟩]

lemma adjoint_sub_le_sub_adjoint (h₁₂ : (U₁ - U₂).HasDenseDomain) : U₁† - U₂† ≤ (U₁ - U₂)† := by
  simp only [sub_eq_add_neg, ← adjoint_neg]
  exact adjoint_add_le_add_adjoint h₁₂

lemma adjoint_compRestricted_le_compRestricted_adjoint [CompleteSpace H']
    {H'' : Type*} [NormedAddCommGroup H''] [InnerProductSpace ℂ H''] {V : H' →ₗ.[ℂ] H''}
    (hV : V.HasDenseDomain) (hVU : (V ∘ᵣ U).HasDenseDomain) : U† ∘ᵣ V† ≤ (V ∘ᵣ U)† := by
  have hU : U.HasDenseDomain := hVU.mono (compRestricted_domain_le V U)
  have h : (U† ∘ᵣ V†).IsFormalAdjoint (V ∘ᵣ U) := by
    intro x y
    have hx := mem_domain_of_mem_compRestricted_domain x
    have hy := mem_domain_of_mem_compRestricted_domain y
    trans ⟪V† ⟨x, x.2.2⟩, U ⟨y, y.2.2⟩⟫_ℂ
    · exact adjoint_isFormalAdjoint hU ⟨V† ⟨x, x.2.2⟩, hx⟩ ⟨y, y.2.2⟩
    exact adjoint_isFormalAdjoint hV ⟨x, x.2.2⟩ ⟨U ⟨y, y.2.2⟩, hy⟩
  exact ⟨fun x hx ↦ mem_adjoint_domain_of_exists _ ⟨(U† ∘ᵣ V†) ⟨x, hx⟩, h ⟨x, hx⟩⟩,
    fun x y hxy ↦ (adjoint_apply_eq hVU y <| hxy ▸ h x).symm⟩

lemma adjoint_pow_le_pow_adjoint {n : ℕ} (h : (T ^ n).HasDenseDomain) : T† ^ n ≤ (T ^ n)† := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hTn : (T ^ n).HasDenseDomain := pow_hasDenseDomain_of_le h n.le_succ
    refine le_trans ?_ (adjoint_compRestricted_le_compRestricted_adjoint hTn h)
    exact pow_succ' T† n ▸ compRestricted_mono_right T† (ih hTn)

/-!
### C.3. Add/sub continuous
-/

lemma HasDenseDomain.adjoint_add_continuous
    (h₁ : T₁.HasDenseDomain) (h₂ : Continuous T₂) (h : T₁.domain ≤ T₂.domain) :
    (T₁ + T₂)† = T₁† + T₂† := by
  have h₂' : T₂†.domain = ⊤ := h₂.adjoint_domain_eq_top
  have h₁₂ : (T₁ + T₂).HasDenseDomain := h₁.mono <| by simp [add_domain, h]
  refine (eq_of_le_of_domain_eq ?_ ?_).symm
  · exact adjoint_add_le_add_adjoint h₁₂
  · ext x
    simp only [add_domain, h₂', inf_top_eq]
    constructor <;> intro h'
    · apply mem_adjoint_domain_of_exists
      use T₁† ⟨x, h'⟩ + T₂† ⟨x, h₂' ▸ mem_top⟩
      intro y
      simp [add_apply, inner_add_left, inner_add_right,
        adjoint_isFormalAdjoint h₁ ⟨x, h'⟩ ⟨y, y.2.1⟩,
        adjoint_isFormalAdjoint (h₁.mono h) ⟨x, h₂' ▸ mem_top⟩ ⟨y, y.2.2⟩]
    · apply mem_adjoint_domain_of_exists
      use (T₁ + T₂)† ⟨x, h'⟩ - T₂† ⟨x, h₂' ▸ mem_top⟩
      intro y
      simp [add_apply, inner_add_right, inner_sub_left,
        adjoint_isFormalAdjoint h₁₂ ⟨x, h'⟩ ⟨y, ⟨y.2, h y.2⟩⟩,
        adjoint_isFormalAdjoint (h₁.mono h) ⟨x, h₂' ▸ mem_top⟩ ⟨y, h y.2⟩]

lemma HasDenseDomain.adjoint_sub_continuous
    (h₁ : T₁.HasDenseDomain) (h₂ : Continuous T₂) (h : T₁.domain ≤ T₂.domain) :
    (T₁ - T₂)† = T₁† - T₂† := by
  simp only [sub_eq_add_neg, ← adjoint_neg]
  exact h₁.adjoint_add_continuous h₂.neg h

end Adjoint

/-!
## D. Polarization identities
-/

section Polarization

open Complex
open scoped InnerProductSpace

/-- The analogue of `inner_map_polarization` for LinearPMap. -/
lemma inner_map_polarization (x y : T.domain) :
    ⟪T y, x⟫_ℂ = (⟪T (x + y), ↑(x + y)⟫_ℂ - ⟪T (x - y), ↑(x - y)⟫_ℂ
      + I * ⟪T (x + I • y), ↑(x + I • y)⟫_ℂ - I * ⟪T (x - I • y), ↑(x - I • y)⟫_ℂ) / 4 := by
  simp only [map_add, coe_add, inner_add_right, inner_add_left, map_sub, AddSubgroupClass.coe_sub,
    inner_sub_right, inner_sub_left, sub_sub, map_smul, SetLike.val_smul, inner_smul_left, conj_I,
    neg_mul, inner_smul_right, mul_add, mul_neg, ← mul_assoc, ← pow_two, I_sq, one_mul, neg_neg,
    sub_neg_eq_add, mul_sub]
  ring

/-- The analogue of `inner_map_polarization'` for LinearPMap. -/
lemma inner_map_polarization' (x y : T.domain) :
    ⟪T x, y⟫_ℂ = (⟪T (x + y), ↑(x + y)⟫_ℂ - ⟪T (x - y), ↑(x - y)⟫_ℂ
      - I * ⟪T (x + I • y), ↑(x + I • y)⟫_ℂ + I * ⟪T (x - I • y), ↑(x - I • y)⟫_ℂ) / 4 := by
  simp only [map_add, coe_add, inner_add_right, inner_add_left, map_sub, AddSubgroupClass.coe_sub,
    inner_sub_right, inner_sub_left, sub_sub, map_smul, SetLike.val_smul, inner_smul_left, conj_I,
    neg_mul, inner_smul_right, mul_add, mul_neg, ← mul_assoc, ← pow_two, I_sq, one_mul, neg_neg,
    sub_neg_eq_add, mul_sub]
  ring

end Polarization

/-!
## E. Orthogonal subspaces
-/

/-- `U.rangeᗮ = U†.ker`

  c.f. `LinearMap.orthogonal_range` and `ContinuousLinearMap.orthogonal_range` -/
lemma HasDenseDomain.orthogonal_range [CompleteSpace H] (h : U.HasDenseDomain) :
    U.toFun.rangeᗮ = U†.toFun.ker.map U†.domain.subtype := by
  ext u
  simp only [mem_orthogonal', Subtype.exists, mem_map, LinearMap.mem_ker, subtype_apply,
    exists_and_right, exists_eq_right, toFun_eq_coe]
  constructor
  · intro h'
    exact ⟨mem_adjoint_domain_of_exists u ⟨0, by simp [h']⟩, adjoint_apply_eq h _ (by simp [h'])⟩
  · intro ⟨hu, hu'⟩ v ⟨x, hxv⟩
    simp [← hxv, ← adjoint_isFormalAdjoint h ⟨u, hu⟩, hu']

/-- `U†.kerᗮ = U.range.closure` -/
lemma HasDenseDomain.orthogonal_adjoint_ker [CompleteSpace H] [CompleteSpace H']
    (h : U.HasDenseDomain) :
    (U†.toFun.ker.map U†.domain.subtype)ᗮ = U.toFun.range.closure :=
  h.orthogonal_range ▸ orthogonal_orthogonal_eq_closure _

end LinearPMap
