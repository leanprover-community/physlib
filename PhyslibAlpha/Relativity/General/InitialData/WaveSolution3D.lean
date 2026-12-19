/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/

module

public import PhyslibAlpha.Relativity.General.InitialData.WaveEnergy3D

/-!

# Regular three-dimensional wave solutions

## i. Overview

This file defines regular solutions of the three-dimensional linear wave
equation on a spatial box and their differences.  Uniqueness follows by
applying the zero-data energy theorem to the difference of two solutions with
the same data.

## ii. Key results

- `WaveField3D` : the wave field, its derivatives and Laplacian.
- `WaveSolution3D` : the regularity, boundary conditions and wave equation for a solution.
- `WaveSolution3D.sub` : the difference of two regular solutions is a regular solution.
- `wave_unique3D_of_same_data` : uniqueness for the 3D wave Cauchy problem.

## iii. Table of contents

- A. Regular solutions and uniqueness

## iv. References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS, 2010, §2.4. [ref: Evans2010PDE]
-/
@[expose] public section

open MeasureTheory BoxIntegral
open scoped Topology

/-! ## A. Regular solutions and uniqueness -/

namespace GeneralRelativity.InitialData

/-- The field `u` together with its first and second partial derivatives and
Laplacian for a three-dimensional wave solution. -/
structure WaveField3D where
  /-- The wave field `u(t, x)`. -/
  u : ℝ → SpaceChart → ℝ
  /-- The time derivative `u_t(t, x)`. -/
  ut : ℝ → SpaceChart → ℝ
  /-- The spatial gradient `∇u(t, x)`. -/
  grad : ℝ → SpaceChart → SpaceChart
  /-- The second time derivative `u_tt(t, x)`. -/
  utt : ℝ → SpaceChart → ℝ
  /-- The time derivative of the gradient `∇u_t(t, x)`. -/
  gradt : ℝ → SpaceChart → SpaceChart
  /-- The spatial derivative of `u_t(t, x)`. -/
  derivUt : ℝ → SpaceChart → SpaceChart →L[ℝ] ℝ
  /-- The spatial derivative of `∇u(t, x)`. -/
  derivGrad : ℝ → SpaceChart → SpaceChart →L[ℝ] SpaceChart
  /-- The spatial Laplacian `Δu(t, x)`. -/
  laplacian : ℝ → SpaceChart → ℝ

/-- The difference of two three-dimensional wave fields, differentiated field by field. -/
def WaveField3D.sub (F G : WaveField3D) : WaveField3D where
  u := fun s x => F.u s x - G.u s x
  ut := fun s x => F.ut s x - G.ut s x
  grad := fun s x => F.grad s x - G.grad s x
  utt := fun s x => F.utt s x - G.utt s x
  gradt := fun s x => F.gradt s x - G.gradt s x
  derivUt := fun s x => F.derivUt s x - G.derivUt s x
  derivGrad := fun s x => F.derivGrad s x - G.derivGrad s x
  laplacian := fun s x => F.laplacian s x - G.laplacian s x

@[simp] lemma WaveField3D.sub_u (F G : WaveField3D) (s : ℝ) (x : SpaceChart) :
    (F.sub G).u s x = F.u s x - G.u s x := rfl

@[simp] lemma WaveField3D.sub_ut (F G : WaveField3D) (s : ℝ) (x : SpaceChart) :
    (F.sub G).ut s x = F.ut s x - G.ut s x := rfl

@[simp] lemma WaveField3D.sub_grad (F G : WaveField3D) (s : ℝ) (x : SpaceChart) :
    (F.sub G).grad s x = F.grad s x - G.grad s x := rfl

@[simp] lemma WaveField3D.sub_utt (F G : WaveField3D) (s : ℝ) (x : SpaceChart) :
    (F.sub G).utt s x = F.utt s x - G.utt s x := rfl

@[simp] lemma WaveField3D.sub_gradt (F G : WaveField3D) (s : ℝ) (x : SpaceChart) :
    (F.sub G).gradt s x = F.gradt s x - G.gradt s x := rfl

@[simp] lemma WaveField3D.sub_derivUt (F G : WaveField3D) (s : ℝ) (x : SpaceChart) :
    (F.sub G).derivUt s x = F.derivUt s x - G.derivUt s x := rfl

@[simp] lemma WaveField3D.sub_derivGrad (F G : WaveField3D) (s : ℝ) (x : SpaceChart) :
    (F.sub G).derivGrad s x = F.derivGrad s x - G.derivGrad s x := rfl

@[simp] lemma WaveField3D.sub_laplacian (F G : WaveField3D) (s : ℝ) (x : SpaceChart) :
    (F.sub G).laplacian s x = F.laplacian s x - G.laplacian s x := rfl

/-- A regular solution of the 3D linear wave equation on a spatial box, with the
derivative fields and boundary conditions used by the energy method.  `M` bounds
the differentiated energy density. -/
structure WaveSolution3D (F : WaveField3D) (I : Box (Fin 3)) (M : ℝ) : Prop where
  hu_t : ∀ s x, HasDerivAt (fun s : ℝ => F.u s x) (F.ut s x) s
  hu_face_upper : ∀ (s : ℝ) (i : Fin 3) (y : Fin 2 → ℝ),
    F.u s (i.insertNth (I.upper i) y) = 0
  hu_face_lower : ∀ (s : ℝ) (i : Fin 3) (y : Fin 2 → ℝ),
    F.u s (i.insertNth (I.lower i) y) = 0
  hut : ∀ s x, HasDerivAt (fun s : ℝ => F.ut s x) (F.utt s x) s
  hgrad : ∀ s x, HasDerivAt (fun s : ℝ => F.grad s x) (F.gradt s x) s
  hut_cont : Continuous (Function.uncurry F.ut)
  hgrad_cont : Continuous (Function.uncurry F.grad)
  hutt_cont : Continuous (Function.uncurry F.utt)
  hgradt_cont : Continuous (Function.uncurry F.gradt)
  hbound : ∀ s x, ‖waveEnergy3DDerivIntegrand F.ut F.utt F.grad F.gradt s x‖ ≤ M
  hut_spatial : ∀ t x, HasFDerivAt (F.ut t) (F.derivUt t x) x
  hgrad_spatial : ∀ t x, HasFDerivAt (F.grad t) (F.derivGrad t x) x
  hlaplacian : ∀ t x, (∑ i : Fin 3, F.derivGrad t x (Pi.single i 1) i) = F.laplacian t x
  hgradut : ∀ (t : ℝ) (x : SpaceChart) (i : Fin 3),
    F.derivUt t x (Pi.single i 1) = F.gradt t x i
  hwave : ∀ t x, F.utt t x = F.laplacian t x
  hdiv_int : ∀ s, IntegrableOn
    (fun x => ∑ i, waveFlux3DDeriv F.ut F.grad F.derivUt F.derivGrad s x (Pi.single i 1) i)
    (Box.Icc I)

/-- The normal derivative vanishes on the upper face of the box, by differentiating the
homogeneous Dirichlet boundary condition in time. -/
lemma WaveSolution3D.ut_face_upper {F : WaveField3D} {I : Box (Fin 3)} {M : ℝ}
    (S : WaveSolution3D F I M) (s : ℝ) (i : Fin 3) (y : Fin 2 → ℝ) :
    F.ut s (i.insertNth (I.upper i) y) = 0 := by
  have hconst : HasDerivAt (fun s' : ℝ => F.u s' (i.insertNth (I.upper i) y)) 0 s := by
    have hfun : (fun s' : ℝ => F.u s' (i.insertNth (I.upper i) y)) = fun _ => (0 : ℝ) :=
      funext fun t => S.hu_face_upper t i y
    simpa [hfun] using hasDerivAt_const s (0 : ℝ)
  exact (S.hu_t s (i.insertNth (I.upper i) y)).unique hconst

/-- The normal derivative vanishes on the lower face of the box, by differentiating the
homogeneous Dirichlet boundary condition in time. -/
lemma WaveSolution3D.ut_face_lower {F : WaveField3D} {I : Box (Fin 3)} {M : ℝ}
    (S : WaveSolution3D F I M) (s : ℝ) (i : Fin 3) (y : Fin 2 → ℝ) :
    F.ut s (i.insertNth (I.lower i) y) = 0 := by
  have hconst : HasDerivAt (fun s' : ℝ => F.u s' (i.insertNth (I.lower i) y)) 0 s := by
    have hfun : (fun s' : ℝ => F.u s' (i.insertNth (I.lower i) y)) = fun _ => (0 : ℝ) :=
      funext fun t => S.hu_face_lower t i y
    simpa [hfun] using hasDerivAt_const s (0 : ℝ)
  exact (S.hu_t s (i.insertNth (I.lower i) y)).unique hconst

/-- **Zero-data uniqueness in 3D.**  A regular wave solution with zero initial
position, velocity and gradient, and homogeneous Dirichlet data for the field,
vanishes on the closed box. -/
lemma wave_zero_of_zero_data3D
    (F : WaveField3D) (I : Box (Fin 3)) (M : ℝ)
    (S : WaveSolution3D F I M)
    (hinit : ∀ x, F.u 0 x = 0)
    (hvel : ∀ x, F.ut 0 x = 0)
    (hgrad0 : ∀ x i, F.grad 0 x i = 0) :
    ∀ t x, x ∈ Box.Icc I → F.u t x = 0 := by
  have hEconst : ∀ t, waveEnergy3D F.ut F.grad I t = waveEnergy3D F.ut F.grad I 0 :=
    waveEnergy3D_eq_initial_of_wave F.ut F.utt F.grad F.gradt F.derivUt F.derivGrad F.laplacian I M
      S.hut S.hgrad S.hut_cont S.hgrad_cont S.hutt_cont S.hgradt_cont S.hbound
      S.hut_spatial S.hgrad_spatial S.hlaplacian S.hgradut S.hwave S.hdiv_int
      S.ut_face_upper S.ut_face_lower
  have hE0 : waveEnergy3D F.ut F.grad I 0 = 0 :=
    waveEnergy3D_eq_zero_initial F.ut F.grad I hvel hgrad0
  have hzero_ut : ∀ t x, x ∈ Box.Ioo I → F.ut t x = 0 := by
    intro t x hx
    have hEt : waveEnergy3D F.ut F.grad I t = 0 := by
      rw [hEconst t, hE0]
    exact (eq_zero_of_waveEnergy3D_eq_zero F.ut F.grad
      S.hut_cont S.hgrad_cont hEt x hx).1
  intro t x hx
  by_cases hxIoo : x ∈ Box.Ioo I
  · have hu_const : F.u t x = F.u 0 x := by
      have hderiv : ∀ s, deriv (fun s : ℝ => F.u s x) s = 0 := by
        intro s
        rw [(S.hu_t s x).deriv, hzero_ut s x hxIoo]
      exact is_const_of_deriv_eq_zero
        (fun s => (S.hu_t s x).differentiableAt) hderiv t 0
    rw [hu_const, hinit x]
  · have hex : ∃ i : Fin 3, x i = I.lower i ∨ x i = I.upper i := by
      by_contra h
      apply hxIoo
      rw [Box.Ioo]
      intro i _
      have hx' : x ∈ Box.Icc I := hx
      rw [Box.Icc_eq_pi] at hx'
      have hxi : I.lower i ≤ x i ∧ x i ≤ I.upper i :=
        hx' i (Set.mem_univ i)
      constructor
      · exact lt_of_le_of_ne hxi.1 (fun heq => h ⟨i, Or.inl heq.symm⟩)
      · exact lt_of_le_of_ne hxi.2 (fun heq => h ⟨i, Or.inr heq⟩)
    obtain ⟨i, hi | hi⟩ := hex
    · have hrepr : i.insertNth (I.lower i) (i.removeNth x) = x := by
        rw [← hi]
        exact Fin.insertNth_self_removeNth i x
      rw [← hrepr]
      exact S.hu_face_lower t i (i.removeNth x)
    · have hrepr : i.insertNth (I.upper i) (i.removeNth x) = x := by
        rw [← hi]
        exact Fin.insertNth_self_removeNth i x
      rw [← hrepr]
      exact S.hu_face_upper t i (i.removeNth x)

/-- The difference of two regular 3D solutions is a regular solution of the same
problem, with the difference of the derivative fields and the difference bound
`Mw` on the differentiated energy density. -/
lemma WaveSolution3D.sub
    (F G : WaveField3D) (I : Box (Fin 3)) (M N Mw : ℝ)
    (S : WaveSolution3D F I M)
    (T : WaveSolution3D G I N)
    (hboundw : ∀ s x,
      ‖waveEnergy3DDerivIntegrand
        (fun s x => F.ut s x - G.ut s x)
        (fun s x => F.utt s x - G.utt s x)
        (fun s x => F.grad s x - G.grad s x)
        (fun s x => F.gradt s x - G.gradt s x) s x‖ ≤ Mw)
    (hdivw : ∀ s, IntegrableOn
      (fun x => ∑ i : Fin 3,
        waveFlux3DDeriv
          (fun s x => F.ut s x - G.ut s x)
          (fun s x => F.grad s x - G.grad s x)
          (fun s x => F.derivUt s x - G.derivUt s x)
          (fun s x => F.derivGrad s x - G.derivGrad s x)
          s x (Pi.single i 1) i) (Box.Icc I)) :
    WaveSolution3D (F.sub G) I Mw := by
  refine {
    hu_t := ?_
    hu_face_upper := ?_
    hu_face_lower := ?_
    hut := ?_
    hgrad := ?_
    hut_cont := ?_
    hgrad_cont := ?_
    hutt_cont := ?_
    hgradt_cont := ?_
    hbound := ?_
    hut_spatial := ?_
    hgrad_spatial := ?_
    hlaplacian := ?_
    hgradut := ?_
    hwave := ?_
    hdiv_int := ?_ }
  · intro s x; exact (S.hu_t s x).sub (T.hu_t s x)
  · intro s i y; simp [(S.hu_face_upper s i y), (T.hu_face_upper s i y)]
  · intro s i y; simp [(S.hu_face_lower s i y), (T.hu_face_lower s i y)]
  · intro s x; exact (S.hut s x).sub (T.hut s x)
  · intro s x; exact (S.hgrad s x).sub (T.hgrad s x)
  · convert S.hut_cont.sub T.hut_cont using 1; funext p; rfl
  · convert S.hgrad_cont.sub T.hgrad_cont using 1; funext p; rfl
  · convert S.hutt_cont.sub T.hutt_cont using 1; funext p; rfl
  · convert S.hgradt_cont.sub T.hgradt_cont using 1; funext p; rfl
  · exact hboundw
  · intro t x; exact (S.hut_spatial t x).sub (T.hut_spatial t x)
  · intro t x; exact (S.hgrad_spatial t x).sub (T.hgrad_spatial t x)
  · intro t x
    simpa [Pi.sub_apply, sub_apply, Finset.sum_sub_distrib] using
      congrArg₂ (fun a b => a - b) (S.hlaplacian t x) (T.hlaplacian t x)
  · intro t x i
    simpa [Pi.sub_apply, sub_apply] using
      congrArg₂ (fun a b => a - b) (S.hgradut t x i) (T.hgradut t x i)
  · intro t x; simp [(S.hwave t x), (T.hwave t x)]
  · exact hdivw

/-- **General-data uniqueness in 3D.**  Two regular wave solutions with the same
initial position, velocity and spatial gradient, and the same homogeneous
Dirichlet data, agree on the closed box.  The proof applies the zero-data theorem
to their difference. -/
lemma wave_unique3D_of_same_data
    (F G : WaveField3D) (I : Box (Fin 3)) (M N Mw : ℝ)
    (S : WaveSolution3D F I M)
    (T : WaveSolution3D G I N)
    (hboundw : ∀ s x,
      ‖waveEnergy3DDerivIntegrand
        (fun s x => F.ut s x - G.ut s x)
        (fun s x => F.utt s x - G.utt s x)
        (fun s x => F.grad s x - G.grad s x)
        (fun s x => F.gradt s x - G.gradt s x) s x‖ ≤ Mw)
    (hdivw : ∀ s, IntegrableOn
      (fun x => ∑ i : Fin 3,
        waveFlux3DDeriv
          (fun s x => F.ut s x - G.ut s x)
          (fun s x => F.grad s x - G.grad s x)
          (fun s x => F.derivUt s x - G.derivUt s x)
          (fun s x => F.derivGrad s x - G.derivGrad s x)
          s x (Pi.single i 1) i) (Box.Icc I))
    (hinit : ∀ x, F.u 0 x = G.u 0 x)
    (hvel : ∀ x, F.ut 0 x = G.ut 0 x)
    (hgrad0 : ∀ x i, F.grad 0 x i = G.grad 0 x i) :
    ∀ t x, x ∈ Box.Icc I → F.u t x = G.u t x := by
  have hW : WaveSolution3D (F.sub G) I Mw :=
    WaveSolution3D.sub F G I M N Mw S T hboundw hdivw
  have hzero := wave_zero_of_zero_data3D (F.sub G) I Mw hW
    (by intro x; simp [hinit x])
    (by intro x; simp [hvel x])
    (by intro x i; simp [Pi.sub_apply, hgrad0 x i])
  intro t x hx
  have h := hzero t x hx
  exact sub_eq_zero.mp h

end GeneralRelativity.InitialData
