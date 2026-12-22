import Curvature.Optical.Bootstrap.Frame.Slices

/-!
# Cap, parallel frame and curvature bounds

Lemma `st:fd112-2:frame`. All constants below are functions of
the original comparison bound alone. The six energy estimates
use the same graph as the moving Hodge frame, including the
specified cap class. The massive face uses this very setting.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Optical.Bootstrap

open Sharp (X Cutoff xt time slab)
open Sharp.Frame (Leaf SlabField Slab Smooth frameLength basis Basis₂ spatialField)
open Heat (Profiles)
open Heat.Parameter (Time)
open Angular (Sphere Space)

variable {K₀ η s h : ℝ} {p : Profiles} {C : Cutoff} {q : ℕ}

theorem constants (hk : 1 ≤ K₀) :
    1 ≤ broadCost K₀ ∧ 1 ≤ ratio K₀ ∧ 1 ≤ traceCost K₀ ∧
    1 ≤ faceCost K₀ ∧ 2 ≤ massiveCost K₀ :=
  ⟨hk.trans (le_broadCost (zero_lt_one.trans_le hk)),one_le_ratio _,one_le_traceCost _,
    one_le_faceCost _,(massive_le (zero_lt_one.trans_le hk)).1⟩

namespace Selection

variable (A : Selection C p K₀ h η s)

def bound (F : SlabField 0 q) :=
  A.setting.energy (A.setting.list F) + A.broad.cap F 2 + A.broad.cap F 4

theorem field_bound {F : SlabField 0 q} (hq : q ≤ 2) (hs : Smooth s F)
    (hf : A.B.FieldBound A.z η F) : A.bound F ≤ ENNReal.ofReal (faceCost K₀ * η) :=
  (A.full_energy hq hs hf).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (le_max_left _ _) A.positive.le))

theorem chi : A.bound A.setting.χ ≤ ENNReal.ofReal (faceCost K₀ * η) :=
  A.field_bound (by decide) (CutTrace.chi_smooth A.setting) A.bounds.chi_fields

theorem zeta : A.bound A.setting.zeta ≤ ENNReal.ofReal (faceCost K₀ * η) :=
  A.field_bound (by decide) A.setting.zeta_smooth A.bounds.zeta_fields

theorem kappa : A.bound A.setting.kappa ≤ ENNReal.ofReal (faceCost K₀ * η) :=
  A.field_bound (by decide) (CutTrace.kappa_smooth A.setting) A.bounds.kappa_fields

theorem kappaBar : A.bound A.setting.kappaBar ≤ ENNReal.ofReal (faceCost K₀ * η) :=
  A.field_bound (by decide) A.setting.kappaBar_smooth A.bounds.kappaBar_fields

theorem defect : A.bound (scalarField A.setting.defect) ≤ ENNReal.ofReal (faceCost K₀ * η) :=
  A.field_bound (by decide) A.defect_smooth A.bounds.defect_fields

theorem kP : A.bound A.setting.kP ≤ ENNReal.ofReal (faceCost K₀ * η) :=
  A.field_bound (by decide) (CutTrace.kP_smooth A.setting) A.bounds.kP_fields

theorem face_energy : Massive.faceEnergy A.setting ≤ ENNReal.ofReal (massiveCost K₀ * η) := by
  have hn := A.positive
  have hp := zero_lt_one.trans_le A.input.one
  have hw := weakCost_pos K₀
  have hc := one_le_faceCost K₀
  have hj : eLpNorm (CutTrace.gauss A.setting) 2 (CutTrace.areaSlab A.setting) ≤
      ENNReal.ofReal (weakCost K₀ * η) := le_trans (le_trans le_add_self le_self_add)
    A.estimates.estimate
  have he {r : ℕ} {F : SlabField 0 r} (hf : A.bound F ≤ ENNReal.ofReal (faceCost K₀ * η)) :
      A.setting.energy (A.setting.list F) ≤ ENNReal.ofReal (faceCost K₀ * η) :=
    le_trans (le_trans le_self_add le_self_add) hf
  refine (add_le_add (add_le_add (add_le_add hj (he A.chi)) (he A.zeta)) (he A.kappaBar)).trans ?_
  repeat rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_
    (mul_le_mul_of_nonneg_right (massive_le hp).2.2 hn.le))
  linarith only [mul_nonneg (zero_le_one.trans hc) hn.le]

theorem trace_bound :
    (⨆ t ∈ Icc 0 s, CutTrace.signalSize A.setting t) +
    (⨆ t ∈ Icc 0 s, CutTrace.size (-(1/2)) (fun x => CutTrace.gauss A.setting (t,x))) ≤
      ENNReal.ofReal (massiveCost K₀ * η) := by
  have h₀ := zero_lt_one.trans_le A.input.one
  refine le_trans ?_ (A.estimates.estimate.trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (weak_le_massiveCost h₀) A.positive.le)))
  exact add_le_add le_self_add (iSup₂_le fun t ht => le_iSup₂_of_le t ht le_self_add)

def massive : Massive.Face (massiveCost K₀) h η s Space Space where
  toSetting := A.setting
  slices := A.slices
  lapse _ hz := Massive.lapse_range (constants A.input.one).2.2.2.2
    (A.B.lapse _ (A.setting.mem hz).1)
  differential := (A.bounds.leaf_differential A.setting rfl).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (massive_le (zero_lt_one.trans_le A.input.one)).2.1 A.positive.le))
  energy_bound := A.face_energy

structure Estimates : Prop where
  constants : 1 ≤ broadCost K₀ ∧ 1 ≤ ratio K₀ ∧ 1 ≤ traceCost K₀ ∧
    1 ≤ faceCost K₀ ∧ 2 ≤ massiveCost K₀
  frame : A.broad.Bounds (planarCost K₀)
  planar : A.planar.Coordinates
  density : ∀ q ∈ ClosedData.cylinder 0 s X, K₀⁻¹ ≤ A.setting.J q ∧ A.setting.J q ≤ K₀
  uniform : A.broad.uniformSize ≤ ENNReal.ofReal (faceCost K₀ * (h+η))
  derivatives : A.broad.derivativeSize + A.rotationSize ≤ ENNReal.ofReal (faceCost K₀ * η)
  chi : A.bound A.setting.χ ≤ ENNReal.ofReal (faceCost K₀ * η)
  zeta : A.bound A.setting.zeta ≤ ENNReal.ofReal (faceCost K₀ * η)
  kappa : A.bound A.setting.kappa ≤ ENNReal.ofReal (faceCost K₀ * η)
  kappaBar : A.bound A.setting.kappaBar ≤ ENNReal.ofReal (faceCost K₀ * η)
  defect : A.bound (scalarField A.setting.defect) ≤ ENNReal.ofReal (faceCost K₀ * η)
  kP : A.bound A.setting.kP ≤ ENNReal.ofReal (faceCost K₀ * η)
  same : A.massive.toSetting = A.setting
  distributions : CutTrace.Distributions A.setting
  trace : (⨆ t ∈ Icc 0 s, CutTrace.signalSize A.setting t) +
    (⨆ t ∈ Icc 0 s, CutTrace.size (-(1/2)) (fun x => CutTrace.gauss A.setting (t,x))) ≤
      ENNReal.ofReal (massiveCost K₀ * η)

theorem frame : A.Estimates :=
  ⟨constants A.input.one,A.broad.bounds,A.coordinates,fun _ hz => A.density hz,A.uniform,
    A.derivatives,A.chi,A.zeta,A.kappa,A.kappaBar,A.defect,A.kP,rfl,A.distributions,A.trace_bound⟩

end Selection
end Curvature.Optical.Bootstrap
