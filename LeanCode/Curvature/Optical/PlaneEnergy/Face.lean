import Curvature.Optical.PlaneEnergy
import Curvature.Optical.Planar.Setting
import Curvature.Optical.Estimates.RayRepresentatives
import Curvature.Geometry.EuclideanComparison

/-!
# Ray and bulk norms on comparable sections

Definition `st:fd109-2:face-norms` and Lemma `st:fd109-2:face-comparison`.
The ray norms take literal suprema. The two positive density changes
preserve the bulk essential supremum, and continuity recovers the
pointwise bound even on the two caps.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Real Manifold
noncomputable section

namespace Curvature.Optical.PlaneEnergy

open Sharp (X slab)
open Sharp.Frame (SlabField Smooth)
open Planar (Base strip)

variable {K s : ℝ} (H : PlaneEnergy K s) {r : ℕ}

/-- The cap uses `H.cap F p` and the bulk uses the lapse as well. -/
def bulk (F : SlabField 0 r) (p : ℝ≥0∞) := eLpNorm (H.length F) p H.ν

def S (F : SlabField 0 r) := H.mixed F 2

def Q (F : SlabField 0 r) :=
  ⨆ x : X, eLpNorm (fun t => H.length F (t,x)) 2 (Sharp.time s)

def I (_H : PlaneEnergy K s) (f : Base → ℝ) :=
  eLpNorm (fun x : X => ∫ t in Icc (0:ℝ) s, f (t,x)) 2 volume

theorem E_eq (F : SlabField 0 r) :
    H.E F = H.bulk F 2 + H.bulk (H.gradient F) 2 + H.bulk (H.DL F) 2 +
      H.cap F 2 + H.cap F 4 := rfl

theorem S_eq (F : SlabField 0 r) :
    H.S F = eLpNorm (fun x => ⨆ t ∈ Icc 0 s, ENNReal.ofReal (H.length F (t,x))) 2 volume :=
  rfl

theorem Q_eq {F : SlabField 0 r} (hf : Smooth s F) :
    H.Q F = ⨆ x, ENNReal.ofReal (√(∫ t in Icc 0 s, H.length F (t,x) ^ 2)) :=
  iSup_congr fun x => (RayRepresentatives.rayL2_eLpNorm (H.length_continuous hf) x).symm

theorem Q_mixed {F : SlabField 0 r} (hf : Smooth s F) :
    H.Q F = Sharp.Q s (H.length F) := by
  have hc := H.length_continuous hf
  refine (RayRepresentatives.rayL2_sup H.time.1.le hc).trans ?_
  apply eLpNorm_congr_enorm_ae
  refine .of_forall fun x => ?_
  rw [enorm_eq_self,Sharp.time,← RayRepresentatives.rayL2_eLpNorm hc x,
    Real.enorm_eq_ofReal_abs,RayRepresentatives.rayL2,abs_of_nonneg (Real.sqrt_nonneg _)]

theorem density (z : Base) : K⁻¹ ≤ H.J z ∧ H.J z ≤ K := (H.P z.1).density z.2

theorem lapse_density {z : Base} (hz : z ∈ strip s) :
    (2*K)⁻¹ ≤ H.n z * H.J z ∧ H.n z * H.J z ≤ K := by
  have hj := H.density z
  have hn := H.lapse z hz
  have hk := (H.P z.1).pos
  constructor
  · rw [mul_inv,← one_div (2:ℝ)]
    exact mul_le_mul hn.1 hj.1 (inv_nonneg.mpr hk.le) ((by norm_num : (0:ℝ) ≤ 1/2).trans hn.1)
  · exact (mul_le_of_le_one_left ((inv_nonneg.mpr hk.le).trans hj.1) hn.2).trans hj.2

theorem bulk_top {V : Type*} [NormedAddCommGroup V] (f : Base → V) :
    eLpNorm f ⊤ H.ν = eLpNorm f ⊤ (slab s) := by
  have hm : ∀ᵐ z ∂H.μ, z ∈ strip s := by
    apply (withDensity_absolutelyContinuous _ _).ae_le
    rw [Sharp.slab_closed]
    exact ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)
  have hn : ∀ᵐ z ∂H.μ, (2:ℝ)⁻¹ ≤ H.n z ∧ H.n z ≤ 2 :=
    hm.mono fun z hz => ⟨by rw [← one_div]; exact (H.lapse z hz).1,
      (H.lapse z hz).2.trans one_le_two⟩
  exact (Sharp.Frame.top_eq (by norm_num : (0:ℝ) < 2) hn f).trans (Sharp.Frame.slab_top H.P f)

theorem pointwise {f : Base → ℝ} (hf : ContinuousOn f (strip s)) {A : ℝ}
    (hb : (eLpNorm f ⊤ H.ν).toReal ≤ A) (hfin : eLpNorm f ⊤ H.ν < ⊤)
    {z : Base} (hz : z ∈ strip s) : |f z| ≤ A := by
  have he : ‖f z‖ₑ ≤ eLpNorm f ⊤ H.ν := by
    rw [H.bulk_top,Planar.Geometry.slab_essSup H.time.1 hf]
    exact le_iSup₂_of_le z hz le_rfl
  rw [← Real.norm_eq_abs,← toReal_enorm]
  exact (ENNReal.toReal_mono hfin.ne he).trans hb

theorem bound {f : Base → ℝ} (hf : ContinuousOn f (strip s)) {A : ℝ} (ha : 0 ≤ A)
    (hb : eLpNorm f ⊤ H.ν ≤ ENNReal.ofReal A) {z : Base} (hz : z ∈ strip s) : |f z| ≤ A :=
  H.pointwise hf (ENNReal.toReal_le_of_le_ofReal ha hb) (hb.trans_lt ENNReal.ofReal_lt_top) hz

theorem section_metric (t : ℝ) :
    let g := (H.P t).riemannian
    (∀ x y : X, √(K⁻¹) * ‖x-y‖ ≤ g.dist x y ∧ g.dist x y ≤ √K * ‖x-y‖) ∧
    g.SequentiallyComplete ∧ @CompleteSpace X g.metric.toUniformSpace :=
  (H.P t).riemannian.metric_comparison (inv_pos.mpr (H.P t).pos)
    ((inv_le_one_of_one_le₀ (H.P t).one_le).trans (H.P t).one_le) (H.P t).bounds

theorem section_geometry (t : ℝ) :
    ConnectedSpace X ∧ IsManifold 𝓘(ℝ,X) ∞ X ∧ IsRiemannian 𝓘(ℝ,X) (H.P t).field ∧
    @CompleteSpace X (H.P t).riemannian.metric.toUniformSpace :=
  ⟨inferInstance,inferInstance,(H.P t).riemannian,(H.section_metric t).2.2⟩

end Curvature.Optical.PlaneEnergy
