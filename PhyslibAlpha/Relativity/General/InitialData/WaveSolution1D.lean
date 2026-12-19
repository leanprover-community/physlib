/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/

module

public import PhyslibAlpha.Relativity.General.InitialData.WaveEnergy

/-!

# Regular one-dimensional wave solutions

## i. Overview

This file defines regular solutions of the one-dimensional wave equation on
`[0, L]` and their differences.  Uniqueness follows by applying the zero-data
energy theorem to the difference of two solutions with the same data.

## ii. Key results

- `WaveField1D` : the wave field together with its first and second derivatives.
- `WaveSolution1D` : the regularity, boundary conditions and wave equation for a solution.
- `WaveSolution1D.sub` : the difference of two regular solutions is a regular solution.
- `wave_zero_of_zero_data` : interior zero-data uniqueness by energy conservation.
- `wave_zero_of_zero_data_Icc` : zero-data uniqueness on the closed interval.
- `wave_unique_of_same_data` : uniqueness for the one-dimensional wave Cauchy problem.

## iii. Table of contents

- A. Regular solutions and uniqueness

## iv. References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS, 2010, §2.4. [ref: Evans2010PDE]
-/
@[expose] public section

/-! ## A. Regular solutions and uniqueness -/

namespace GeneralRelativity.InitialData

/-- The field `u` together with its first and second partial derivatives for a
one-dimensional wave solution. -/
structure WaveField1D where
  /-- The wave field `u(t, x)`. -/
  u : ℝ → ℝ → ℝ
  /-- The time derivative `u_t(t, x)`. -/
  ut : ℝ → ℝ → ℝ
  /-- The spatial derivative `u_x(t, x)`. -/
  ux : ℝ → ℝ → ℝ
  /-- The second time derivative `u_tt(t, x)`. -/
  utt : ℝ → ℝ → ℝ
  /-- The mixed derivative `u_xt(t, x)`. -/
  uxt : ℝ → ℝ → ℝ
  /-- The mixed derivative `u_tx(t, x)`. -/
  utx : ℝ → ℝ → ℝ
  /-- The second spatial derivative `u_xx(t, x)`. -/
  uxx : ℝ → ℝ → ℝ

/-- The difference of two one-dimensional wave fields, differentiated field by field. -/
def WaveField1D.sub (F G : WaveField1D) : WaveField1D where
  u := fun s x => F.u s x - G.u s x
  ut := fun s x => F.ut s x - G.ut s x
  ux := fun s x => F.ux s x - G.ux s x
  utt := fun s x => F.utt s x - G.utt s x
  uxt := fun s x => F.uxt s x - G.uxt s x
  utx := fun s x => F.utx s x - G.utx s x
  uxx := fun s x => F.uxx s x - G.uxx s x

@[simp] lemma WaveField1D.sub_u (F G : WaveField1D) (s x : ℝ) :
    (F.sub G).u s x = F.u s x - G.u s x := rfl

@[simp] lemma WaveField1D.sub_ut (F G : WaveField1D) (s x : ℝ) :
    (F.sub G).ut s x = F.ut s x - G.ut s x := rfl

@[simp] lemma WaveField1D.sub_ux (F G : WaveField1D) (s x : ℝ) :
    (F.sub G).ux s x = F.ux s x - G.ux s x := rfl

@[simp] lemma WaveField1D.sub_utt (F G : WaveField1D) (s x : ℝ) :
    (F.sub G).utt s x = F.utt s x - G.utt s x := rfl

@[simp] lemma WaveField1D.sub_uxt (F G : WaveField1D) (s x : ℝ) :
    (F.sub G).uxt s x = F.uxt s x - G.uxt s x := rfl

@[simp] lemma WaveField1D.sub_utx (F G : WaveField1D) (s x : ℝ) :
    (F.sub G).utx s x = F.utx s x - G.utx s x := rfl

@[simp] lemma WaveField1D.sub_uxx (F G : WaveField1D) (s x : ℝ) :
    (F.sub G).uxx s x = F.uxx s x - G.uxx s x := rfl

/-- A regular solution of the one-dimensional wave equation on `[0, L]`, with
the derivative fields and vanishing time derivative at the endpoints used by the
energy method.  The bound `M` is a regularity bound on the differentiated energy
density. -/
structure WaveSolution1D (F : WaveField1D) (L M : ℝ) : Prop where
  hu_t : ∀ s x, HasDerivAt (fun s : ℝ => F.u s x) (F.ut s x) s
  hut : ∀ s x, HasDerivAt (fun s : ℝ => F.ut s x) (F.utt s x) s
  hux : ∀ s x, HasDerivAt (fun s : ℝ => F.ux s x) (F.uxt s x) s
  hut_x : ∀ s x, HasDerivAt (fun x : ℝ => F.ut s x) (F.utx s x) x
  hux_x : ∀ s x, HasDerivAt (fun x : ℝ => F.ux s x) (F.uxx s x) x
  hut_cont : Continuous (Function.uncurry F.ut)
  hux_cont : Continuous (Function.uncurry F.ux)
  hutt_cont : Continuous (Function.uncurry F.utt)
  huxt_cont : Continuous (Function.uncurry F.uxt)
  hutx_cont : Continuous (Function.uncurry F.utx)
  huxx_cont : Continuous (Function.uncurry F.uxx)
  hbound : ∀ s x, ‖waveEnergyDerivIntegrand F.ut F.ux F.utt F.uxt s x‖ ≤ M
  hwave : ∀ s x, F.utt s x = F.uxx s x
  hmixed : ∀ s x, F.uxt s x = F.utx s x
  hbc0 : ∀ s, F.ut s 0 = 0
  hbcL : ∀ s, F.ut s L = 0

/-- Interior zero-data uniqueness for the one-dimensional wave equation, proved
by the energy method.  The hypotheses bundle the differentiability, continuity,
mixed-partial symmetry and homogeneous Dirichlet data used by the energy
identity; these are regularity assumptions, not additional physical premises. -/
lemma wave_zero_of_zero_data
    (F : WaveField1D) (L M : ℝ) (hL : 0 < L)
    (S : WaveSolution1D F L M)
    (hinit : ∀ x, F.u 0 x = 0)
    (hvel : ∀ x, F.ut 0 x = 0)
    (hux0 : ∀ x, F.ux 0 x = 0) :
    ∀ t x, x ∈ Set.Ioo 0 L → F.u t x = 0 := by
  intro t x hx
  have hE0 : waveEnergy F.ut F.ux L 0 = 0 :=
    waveEnergy_eq_zero_initial F.ut F.ux L hvel hux0
  have hEconst : ∀ s, waveEnergy F.ut F.ux L s = waveEnergy F.ut F.ux L 0 :=
    waveEnergy_eq_initial F.ut F.ux F.utt F.uxt F.utx F.uxx L M
      S.hut S.hux S.hut_x S.hux_x
      S.hut_cont S.hux_cont S.hutt_cont S.huxt_cont S.hutx_cont S.huxx_cont
      S.hbound S.hwave S.hmixed S.hbc0 S.hbcL
  have hsec_ut : ∀ s, Continuous (fun x : ℝ => F.ut s x) := fun s =>
    S.hut_cont.comp (continuous_const.prodMk continuous_id)
  have hsec_ux : ∀ s, Continuous (fun x : ℝ => F.ux s x) := fun s =>
    S.hux_cont.comp (continuous_const.prodMk continuous_id)
  have hzero : ∀ s, F.ut s x = 0 := by
    intro s
    have hEs : waveEnergy F.ut F.ux L s = 0 := by rw [hEconst s, hE0]
    exact (eq_zero_of_waveEnergy_eq_zero F.ut F.ux (hsec_ut s) (hsec_ux s) hL hEs
      x ⟨hx.1, le_of_lt hx.2⟩).1
  have hu_const : F.u t x = F.u 0 x := by
    have hderiv : ∀ s, deriv (fun s : ℝ => F.u s x) s = 0 := by
      intro s
      rw [(S.hu_t s x).deriv, hzero s]
    exact is_const_of_deriv_eq_zero
      (fun s => (S.hu_t s x).differentiableAt) hderiv t 0
  rw [hu_const, hinit x]

/-- Zero-data uniqueness on the closed interval.  The interior is covered by
the energy argument; the endpoints follow from the homogeneous Dirichlet
boundary values. -/
lemma wave_zero_of_zero_data_Icc
    (F : WaveField1D) (L M : ℝ) (hL : 0 < L)
    (S : WaveSolution1D F L M)
    (hinit : ∀ x, F.u 0 x = 0)
    (hvel : ∀ x, F.ut 0 x = 0)
    (hux0 : ∀ x, F.ux 0 x = 0)
    (hdir0 : ∀ s, F.u s 0 = 0) (hdirL : ∀ s, F.u s L = 0) :
    ∀ t x, x ∈ Set.Icc 0 L → F.u t x = 0 := by
  intro t x hx
  rcases eq_or_lt_of_le hx.1 with hx0 | hx0
  · have hx0' : x = 0 := hx0.symm
    rw [hx0']
    exact hdir0 t
  rcases eq_or_lt_of_le hx.2 with hxL | hxL
  · rw [hxL]
    exact hdirL t
  · exact wave_zero_of_zero_data F L M hL S hinit hvel hux0 t x ⟨hx0, hxL⟩

/-- The difference of two regular solutions is a regular solution of the same
problem, with the difference of the derivative fields and the difference bound
`Mw` on the differentiated energy density. -/
lemma WaveSolution1D.sub
    (F G : WaveField1D) (L Mu Mv Mw : ℝ)
    (S : WaveSolution1D F L Mu)
    (T : WaveSolution1D G L Mv)
    (hboundw : ∀ s x, ‖waveEnergyDerivIntegrand
      (fun s x => F.ut s x - G.ut s x)
      (fun s x => F.ux s x - G.ux s x)
      (fun s x => F.utt s x - G.utt s x)
      (fun s x => F.uxt s x - G.uxt s x) s x‖ ≤ Mw) :
    WaveSolution1D (F.sub G) L Mw := by
  refine {
    hu_t := ?_
    hut := ?_
    hux := ?_
    hut_x := ?_
    hux_x := ?_
    hut_cont := ?_
    hux_cont := ?_
    hutt_cont := ?_
    huxt_cont := ?_
    hutx_cont := ?_
    huxx_cont := ?_
    hbound := ?_
    hwave := ?_
    hmixed := ?_
    hbc0 := ?_
    hbcL := ?_ }
  · intro s x; exact (S.hu_t s x).sub (T.hu_t s x)
  · intro s x; exact (S.hut s x).sub (T.hut s x)
  · intro s x; exact (S.hux s x).sub (T.hux s x)
  · intro s x; exact (S.hut_x s x).sub (T.hut_x s x)
  · intro s x; exact (S.hux_x s x).sub (T.hux_x s x)
  · convert S.hut_cont.sub T.hut_cont using 1; funext p; rfl
  · convert S.hux_cont.sub T.hux_cont using 1; funext p; rfl
  · convert S.hutt_cont.sub T.hutt_cont using 1; funext p; rfl
  · convert S.huxt_cont.sub T.huxt_cont using 1; funext p; rfl
  · convert S.hutx_cont.sub T.hutx_cont using 1; funext p; rfl
  · convert S.huxx_cont.sub T.huxx_cont using 1; funext p; rfl
  · exact hboundw
  · intro s x; simp [(S.hwave s x), (T.hwave s x)]
  · intro s x; simp [(S.hmixed s x), (T.hmixed s x)]
  · intro s; simp [(S.hbc0 s), (T.hbc0 s)]
  · intro s; simp [(S.hbcL s), (T.hbcL s)]

/-- **General-data uniqueness for the 1D wave Cauchy problem.**  Two regular
solutions with the same initial position, velocity and spatial derivative, and
the same Dirichlet boundary values, agree on the closed interval. -/
lemma wave_unique_of_same_data
    (F G : WaveField1D) (L Mu Mv Mw : ℝ) (hL : 0 < L)
    (S : WaveSolution1D F L Mu)
    (T : WaveSolution1D G L Mv)
    (hboundw : ∀ s x, ‖waveEnergyDerivIntegrand
      (fun s x => F.ut s x - G.ut s x)
      (fun s x => F.ux s x - G.ux s x)
      (fun s x => F.utt s x - G.utt s x)
      (fun s x => F.uxt s x - G.uxt s x) s x‖ ≤ Mw)
    (hinit : ∀ x, F.u 0 x = G.u 0 x)
    (hvel : ∀ x, F.ut 0 x = G.ut 0 x)
    (hux0 : ∀ x, F.ux 0 x = G.ux 0 x)
    (hbd0 : ∀ s, F.u s 0 = G.u s 0) (hbdL : ∀ s, F.u s L = G.u s L) :
    ∀ t x, x ∈ Set.Icc 0 L → F.u t x = G.u t x := by
  let W : WaveField1D := F.sub G
  have hW : WaveSolution1D W L Mw :=
    WaveSolution1D.sub F G L Mu Mv Mw S T hboundw
  have hinitw : ∀ x, W.u 0 x = 0 := by
    intro x
    dsimp only [W]
    simp [hinit x]
  have hvelw : ∀ x, W.ut 0 x = 0 := by
    intro x
    dsimp only [W]
    simp [hvel x]
  have hux0w : ∀ x, W.ux 0 x = 0 := by
    intro x
    dsimp only [W]
    simp [hux0 x]
  have hbd0w : ∀ s, W.u s 0 = 0 := by
    intro s
    dsimp only [W]
    simp [hbd0 s]
  have hbdLw : ∀ s, W.u s L = 0 := by
    intro s
    dsimp only [W]
    simp [hbdL s]

  have hzero := wave_zero_of_zero_data_Icc W L Mw hL hW hinitw hvelw hux0w hbd0w hbdLw
  intro t x hx
  have h := hzero t x hx
  dsimp only [W] at h
  simp only [WaveField1D.sub_u] at h
  exact sub_eq_zero.mp h

end GeneralRelativity.InitialData
