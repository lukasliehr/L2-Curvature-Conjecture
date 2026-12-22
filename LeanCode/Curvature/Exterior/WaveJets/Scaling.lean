import Curvature.Exterior.WaveJets.Contractions

/-!
# Changing the wave coefficient to scaled coordinates

In `st:fd094-2:wave-jets`, hold the angle fixed when taking
the spatial divergence. The derivative of the angular chart then
vanishes. The same dilation acts on the metric derivative in the
connection term.
-/

open Filter Set
open scoped Matrix.Norms.Frobenius ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Exterior.WaveJets

open Angular (Sphere Space ChartPlane)
open Einstein (Mat)
open RoundJets (W Index omega U)
open Normalized (G N Ω P b)
open Sobolev (axis)

set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

variable {Λ R R₀ S s : ℝ} {d : ScaledPhase Λ R R₀ S} {c : Index} {w : W}

def kR (d : ScaledPhase Λ R R₀ S) (s : ℝ) (Y : Space) :=
  WaveFormula.k d (R*s) (R • Y)

def wave (d : ScaledPhase Λ R R₀ S) (c : Index) (s : ℝ) (w : W) :=
  WaveFormula.wave d (R*s) (R • w.fst) (omega c w.snd)

def dh (d : ScaledPhase Λ R R₀ S) (s : ℝ) (w : W) : MetricDerivative :=
  fderiv ℝ (fun y => d.h s y - 1) w.fst

theorem k_smooth (hs : s ∈ d.J) : ContDiff ℝ ∞ (kR d s) :=
  (WaveFormula.k_slice d (d.scaled_time hs)).comp (R • ContinuousLinearMap.id ℝ Space).contDiff

theorem normal_eq (hs : s ∈ d.J) (c : Index) (w : W) :
    N d c s w = WaveFormula.N d (R*s) (R • w.fst) (omega c w.snd) := by
  rw [Normalized.N, Normalized.P, d.p_eq hs]
  rfl

theorem b_eq (hs : s ∈ d.J) (c : Index) (w : W) :
    b d c s w = WaveFormula.b d (R*s) (R • w.fst) (omega c w.snd) := by
  rw [Normalized.b, Normalized.P, d.p_eq hs]
  rfl

theorem regular (hs : s ∈ d.J) (c : Index) (hw : w.snd ∈ U) :
    ContDiffAt ℝ ∞ (N d c s) w ∧ ContDiffAt ℝ ∞ (fun v => (b d c s v)⁻¹) w := by
  have hp := d.p_ne_zero hs w.fst (omega c w.snd)
  have hc := (Star.smooth (d.μ_pos hs w.fst hp)).comp w
    ((Normalized.smooth_G hs).contDiffAt.prodMk (Normalized.smooth_P c hs hw))
  exact ⟨hc.snd.snd.snd,hc.snd.snd.fst.inv (Star.β_pos (d.G_pos hs w.fst) hp).ne'⟩

theorem metric_derivative (hs : s ∈ d.J) (w : W) :
    dh d s w = R • fderiv ℝ (WaveFormula.spatial d (R*s)) (R • w.fst) := by
  let T : Space →L[ℝ] Space := R • ContinuousLinearMap.id ℝ Space
  have h : DifferentiableAt ℝ (WaveFormula.spatial d (R*s)) (T w.fst) :=
    (d.smooth_g.spatial (d.scaled_time hs)).differentiable (by simp) _
  rw [dh, fderiv_sub_const]
  change fderiv ℝ (WaveFormula.spatial d (R*s) ∘ T) w.fst = _
  erw [(h.hasFDerivAt.comp w.fst T.hasFDerivAt).fderiv]
  ext v
  simp only [ContinuousLinearMap.comp_apply,T,smul_apply,ContinuousLinearMap.id_apply,map_smul]

theorem normal_derivative (hs : s ∈ d.J) (c : Index) (hw : w.snd ∈ U) (v : Space) :
    fderiv ℝ (N d c s + Ω c) w (WithLp.toLp 2 (v,0)) =
      R • fderiv ℝ (fun y => WaveFormula.N d (R*s) y (omega c w.snd)) (R • w.fst) v := by
  let T : Space →L[ℝ] Space := R • ContinuousLinearMap.id ℝ Space
  let A := (WithLp.prodContinuousLinearEquiv 2 ℝ Space ChartPlane).symm.toContinuousLinearMap
  let Z := fun y : Space => A (y,w.snd)
  let V := fun y => WaveFormula.N d (R*s) y (omega c w.snd)
  have hv : ContDiffOn ℝ ∞ V univ :=
    (WaveFormula.normal_smooth d (omega c w.snd)).comp (f := fun y : Space => (R*s,y))
      (contDiffOn_const.prodMk contDiffOn_id) fun _ hx => ⟨d.scaled_time hs,hx⟩
  have hd := ((contDiffOn_univ.mp hv).differentiable (by simp) (T w.fst)).hasFDerivAt
  have hi := (hd.comp w.fst T.hasFDerivAt).add_const (Ω c w)
  have hZ := A.hasFDerivAt.comp w.fst (hasFDerivAt_prodMk_left (𝕜 := ℝ) w.fst w.snd)
  have hn : ContDiffAt ℝ ∞ (N d c s + Ω c) w :=
    (regular hs c hw).1.add (Normalized.smooth_Ω c hw)
  have hf := (hn.differentiableAt (by simp)).hasFDerivAt.comp (f := Z) w.fst hZ
  have he : (N d c s + Ω c) ∘ Z = fun y => (V ∘ T) y + Ω c w := by
    funext y
    rw [Function.comp_apply,Pi.add_apply,normal_eq hs]
    rfl
  rw [he] at hf
  exact (DFunLike.congr_fun (hf.unique hi) v).trans (map_smul (fderiv ℝ V (T w.fst)) R v)

theorem divergence (hs : s ∈ d.J) (c : Index) (hw : w.snd ∈ U) :
    R⁻¹ * (trace (fderiv ℝ (N d c s + Ω c) w) +
      ⟪connection (G d s w) (dh d s w), N d c s w⟫) =
      WaveFormula.divergence d (R*s) (R • w.fst) (omega c w.snd) := by
  erw [metric_derivative hs w, map_smul (connection (G d s w)), real_inner_smul_left, trace_apply]
  simp_rw [normal_derivative hs c hw,PiLp.smul_apply,smul_eq_mul]
  rw [← Finset.mul_sum, ← mul_add, inv_mul_cancel_left₀ d.scale_pos.ne',
    connection_apply, normal_eq hs]
  rfl

end Curvature.Exterior.WaveJets
