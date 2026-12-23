import Curvature.Connection.Equations.First
import Curvature.Connection.Equations.Spatial
import Curvature.Coulomb.TimeRecord.Potential
import Curvature.Coulomb.TimeRecord.WaveTerms

/-!
# The wave operator of the potential in the labels

For `st:fd198-1:time-record`. By the trace of the wave operator over `T` and the leaf frame,
`□u = -T²u + ∑ e_i e_i u - ∑ (A_i)_{li} e_l u + ∑ a_i e_i u`. Pulled back by the label map this is
the expression of the preceding module, so the spatial derivatives of the entries of `□B` are
continuous paths in `L²`.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Coulomb.TimeRecord

open Bel (ChartPoint ChartSmooth)
open Connection (D)
open Harmonic (X)
open LowReference (ClassN)
open Optical.Lapse (Framed slab)
open Optical.Lapse.Labels (A_push D_push conn_push framed)
open Strategy (Pair Slab)

local notation "A₄" => 𝓡∂ 4

universe u
variable (S : Slab.{u}) {F : ℝ × X → S.M} (P : NormalLapse.Product (V := X) A₄ S.g S.J S.t F)

theorem slope_boost {a : ℝ} (B : Framed a) (i : Fin 3) {z : ChartPoint} (hz : z ∈ slab a) :
    logSlope B i z = B.aa i z := by
  have hn := (B.n_pos hz).ne'
  have h := ((B.smooth_n.smoothOn.differentiableOn (by simp) z hz).hasFDerivWithinAt.log hn)
  rw [logSlope,h.fderivWithin (B.unique z hz)]
  change (B.n z)⁻¹ * B.ds B.n i z = _
  rw [B.ds_lapse hz i,inv_mul_cancel_left₀ hn]

/-- The wave operator of a smooth scalar in the labels. -/
theorem box_label {v : S.M → ℝ} (hv : SmoothScalar A₄ v) {u : ChartPoint → ℝ}
    (hu : ∀ z ∈ slab S.τ, u z = v (F z)) {z : ChartPoint} (hz : z ∈ slab S.τ) :
    S.setting.box v (F z) = waveLabel (framed P S.setting) u z := by
  let C := S.setting
  let B := framed P C
  have ha := B.length
  have hs : ChartSmooth (slab S.τ) u := (Optical.Lapse.Labels.scalar_smooth P hv).congr hu
  have d₁ (μ : Fin 4) : ∀ y ∈ slab S.τ,
      fderivWithin ℝ u (slab S.τ) y (B.e μ y) = D A₄ (C.e μ) v (F y) :=
    fun y hy => D_push hv hu hy μ
  have d₂ (μ : Fin 4) : fderivWithin ℝ (fun y => fderivWithin ℝ u (slab S.τ) y (B.e μ y))
      (slab S.τ) z (B.e μ z) = D A₄ (C.e μ) (D A₄ (C.e μ) v) (F z) :=
    D_push (hv.directional (C.smooth μ)) (d₁ μ) hz μ
  have hT (f : ChartPoint → ℝ) {y : ChartPoint} (hy : y ∈ slab S.τ) :
      fderivWithin ℝ f (slab S.τ) y (B.e 0 y) = (B.n y)⁻¹ * (labelSlab ha).dt f y := by
    have he : B.e 0 y = (B.n y)⁻¹ • ((1:ℝ),(0:X)) :=
      (B.e_zero hy).trans (Prod.ext (mul_one _).symm (smul_zero _).symm)
    rw [he,map_smul,smul_eq_mul]
    rfl
  have hw : ChartSmooth (labelSlab ha).Ω fun y => (B.n y)⁻¹ :=
    (LowReference.smooth_iff ha).mpr (B.smooth_n.smoothOn.inv fun _ hz => (B.n_pos hz).ne')
  have ht : D A₄ (C.e 0) (D A₄ (C.e 0) v) (F z) = (B.n z)⁻¹ *
      ((labelSlab ha).dt (fun y => (B.n y)⁻¹) z * (labelSlab ha).dt u z +
        (B.n z)⁻¹ * (labelSlab ha).dt ((labelSlab ha).dt u) z) := by
    rw [← d₂ 0,hT _ hz]
    refine congrArg ((B.n z)⁻¹ * ·) ?_
    refine (Connection.Temporal.Continuity.Slab.der_congr (S := labelSlab ha)
      (fun y hy => hT u hy) hz).trans ?_
    exact Connection.Temporal.Continuity.Slab.der_mul (S := labelSlab ha) hw
      (Connection.Temporal.Continuity.Slab.der_smooth (S := labelSlab ha) hs) hz
  have hβ (l : Fin 3) : C.beta l (F z) = ∑ i : Fin 3, B.conn i.succ l.succ i.succ z := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have h : B.conn i.succ l.succ i.succ z =
        Connection.sign l.succ * C.A i.succ (F z) l.succ i.succ :=
      conn_push (P := P) (C := C) hz i.succ l.succ i.succ
    rw [h,Connection.sign_succ,one_mul]
    rfl
  have hα (i : Fin 3) : C.a i (F z) = logSlope B i z := by
    rw [slope_boost B i hz,← (C.temporal_boost i (F z)).2.1,Optical.Lapse.Framed.aa]
    exact congrFun (congrFun (A_push (P := P) (C := C) hz 0).symm i.succ) 0
  have h₀ := C.wave_splitting hv (F z)
  rw [C.lap_eq_div] at h₀
  refine h₀.trans ?_
  have h₁ : C.T (C.T v) (F z) = _ := ht
  have h₂ : C.divSpace (fun i q => C.d v q i) (F z) =
      ∑ i, B.ds (B.ds u i) i z + ∑ l, (-1 * ∑ i : Fin 3, B.conn i.succ l.succ i.succ z) *
        B.ds u l z := by
    rw [Connection.Setting.divSpace,sub_eq_add_neg,← Finset.sum_neg_distrib]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => (d₂ i.succ).symm)
      (Finset.sum_congr rfl fun l _ => ?_)
    rw [hβ,show C.d v (F z) l = B.ds u l z from (d₁ l.succ z hz).symm]
    ring
  have h₃ : C.dotA v (F z) = ∑ i, logSlope B i z * B.ds u i z :=
    Finset.sum_congr rfl fun i _ => by
      rw [hα,show C.d v (F z) i = B.ds u i z from (d₁ i.succ z hz).symm]
  rw [h₁,h₂,h₃,waveLabel]
  ring

end Curvature.Coulomb.TimeRecord
