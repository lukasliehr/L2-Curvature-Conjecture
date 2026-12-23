import Curvature.Aggregation.AngularSlots.Centre

/-!
# The scalar symbols of a slot and the norms on the faces

For `st:fd144-1:single-slots` and `st:fd144-1:slots`. The scalar of a slot is `f`, its screen
differential `d_P f` or its normal derivative `Nf`, each at the angle of the cap and extended by
projection. The components are jointly Borel and vanish off the closed label interval of `f`. The
own norms satisfy the triangle inequality and Hölder's inequality for lengths on the slab.
-/

open Filter Set MeasureTheory Metric Module
open scoped ContDiff Manifold Topology ENNReal
noncomputable section

namespace Curvature.Aggregation.CapInputs

open Angular (Space Sphere σ)
open Background (holder_nonnegative)
open Dispersive.Rays (scalar joint_scalar joint_diff joint_N joint_gradP)
open Optical Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.NormalData (Event)
open Slab (side)
open TransportCap (SliceFrame)

variable {S Kg : ℝ}

/-! ### The scalar symbols -/

/-- The scalar symbols of a slot: `f`, `d_P f` and `Nf`. -/
inductive ScalarSlot
  | f | dP | N

/-- The number of slots of a scalar symbol. -/
def ScalarSlot.rank : ScalarSlot → ℕ
  | f => 0
  | dP => 1
  | N => 0

namespace SymbolData

variable {G : ChartedSlab S Kg} (F : SymbolData G)

/-- The scalar symbols as covariant spatial tensors, `d_P f` with its extension by projection. -/
def scalarTensor : (s : ScalarSlot) → Event → Sphere → Space [×s.rank]→L[ℝ] ℝ
  | .f, q, θ => scalar Space (F.f q θ)
  | .dP, q, θ => one (Canonical.screenD G.phase q θ fun q => F.f q θ)
  | .N, q, θ => scalar Space (G.normalD θ (fun q => F.f q θ) q)

/-- The metric length of a scalar symbol. -/
def scalarSize (s : ScalarSlot) (q : Event) (θ : Sphere) : ℝ :=
  Canonical.len G.slab q (F.scalarTensor s q θ)

/-- The components of a scalar symbol in a frame of the slices. -/
def scalarArray (e : SliceFrame G.slab) (s : ScalarSlot) (q : Event) (θ : Sphere) :
    Slots s.rank :=
  WithLp.toLp 2 fun I => (F.scalarTensor s q θ fun i => e.basis q (I i) : ℂ)

theorem scalarSize_dP (q : Event) (θ : Sphere) :
    F.scalarSize .dP q θ = G.gradP θ (fun q => F.f q θ) q := rfl

section Slab

variable {q : Event} (hq : q.1 ∈ Icc 0 S)
include hq

theorem scalarSize_f (θ : Sphere) : F.scalarSize .f q θ = |F.f q θ| := by
  rw [scalarSize,scalarTensor]
  exact G.len_scalar hq _

theorem scalarSize_N (θ : Sphere) :
    F.scalarSize .N q θ = |G.normalD θ (fun q => F.f q θ) q| := by
  rw [scalarSize,scalarTensor]
  exact G.len_scalar hq _

theorem scalarArray_norm (e : SliceFrame G.slab) (s : ScalarSlot) (θ : Sphere) :
    ‖F.scalarArray e s q θ‖ = F.scalarSize s q θ := by
  rw [scalarSize,Canonical.len_frame (D := G.slab) hq (e.ortho q hq),EuclideanSpace.norm_eq]
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun I _ => ?_)
  exact congrArg (· ^ 2) (Complex.norm_real _)

/-- The scalar symbols vanish off the closed label interval of `f`. -/
theorem scalarArray_off (e : SliceFrame G.slab) (s : ScalarSlot) {θ : Sphere}
    (hθ : G.phase.phase θ q ∉ Icc F.lo F.hi) : F.scalarArray e s q θ = 0 := by
  have h₁ : (fun q => F.f q θ) =ᶠ[𝓝[side (Icc 0 S) Space] q] fun _ => 0 := by
    have hu : ContinuousOn (fun q : Event => G.phase.phase θ q) (side (Icc 0 S) Space) :=
      (PhaseSlab.joint_continuousOn (PhaseSlab.joint_u (P := G.phase))).comp
        (f := fun z : Event => (z,θ)) (continuous_id.prodMk continuous_const).continuousOn
          fun z hz => ⟨⟨hz.1,mem_univ _⟩,mem_univ _⟩
    filter_upwards [self_mem_nhdsWithin,
      hu q ⟨hq,mem_univ _⟩ (isClosed_Icc.isOpen_compl.mem_nhds hθ)] with z hz hz'
    exact F.off z hz.1 θ hz'
  have h₂ : F.f q θ = 0 := F.off q hq θ hθ
  have h₃ : diff (E := Space) (Time.Domain.closedInterval G.pos) (fun q => F.f q θ) q = 0 := by
    change fderivWithin ℝ (fun q => F.f q θ) (side (Icc 0 S) Space) q = 0
    rw [h₁.fderivWithin_eq h₂]
    exact fderivWithin_const_apply _
  ext I
  change ((F.scalarTensor s q θ fun i => e.basis q (I i) : ℝ) : ℂ) = 0
  refine Complex.ofReal_eq_zero.mpr ?_
  cases s with
  | f => exact h₂
  | dP =>
    change diff (E := Space) (Time.Domain.closedInterval G.pos) (fun q => F.f q θ) q _ = 0
    rw [h₃]
    rfl
  | N =>
    change diff (E := Space) (Time.Domain.closedInterval G.pos) (fun q => F.f q θ) q _ = 0
    rw [h₃]
    rfl

end Slab

/-- The components of the scalar symbols are jointly Borel. -/
theorem scalarArray_borel (e : SliceFrame G.slab) (s : ScalarSlot) :
    JointBorel S (F.scalarArray e s) := by
  cases s with
  | f => exact G.tensor_borel e (joint_scalar F.f_joint)
  | dP =>
    refine (G.tensor_borel e (joint_gradP F.f_joint)).congr fun q hq θ => ?_
    ext I
    refine congrArg Complex.ofReal ?_
    change _ = diff (E := Space) (Time.Domain.closedInterval G.pos) (fun q => F.f q θ) q
      (G.phase.proj q θ (0,e.basis q (I (0 : Fin 1))))
    rw [PhaseSlab.proj_slice]
    rfl
  | N => exact G.tensor_borel e (joint_scalar (joint_diff F.f_joint joint_N))

end SymbolData

/-! ### Own norms -/

namespace ChartedSlab

variable (G : ChartedSlab S Kg) {B : Set Sphere} {d : ℝ≥0∞} {W W₁ W₂ : Type*}
    [NormedAddCommGroup W] [NormedAddCommGroup W₁] [NormedAddCommGroup W₂]
    {X : Event → Sphere → W} {X₁ : Event → Sphere → W₁} {X₂ : Event → Sphere → W₂}

theorem own_le_of {C : ℝ≥0∞} (h : ∀ θ ∈ B, ∀ v, eLpNorm (fun q => X q θ) d (G.face v θ) ≤ C) :
    G.own B d X ≤ C := iSup₂_le fun θ hθ => iSup_le fun v => h θ hθ v

theorem le_own {θ : Sphere} (hθ : θ ∈ B) (v : ℝ) :
    eLpNorm (fun q => X q θ) d (G.face v θ) ≤ G.own B d X :=
  (le_iSup (fun v => eLpNorm (fun q => X q θ) d (G.face v θ)) v).trans
    (le_iSup₂ (f := fun θ (_ : θ ∈ B) => ⨆ v, eLpNorm (fun q => X q θ) d (G.face v θ)) θ hθ)

/-- The own norm depends only on the lengths on the slab. -/
theorem own_scale {c : ℝ} (h : ∀ q : Event, q.1 ∈ Icc 0 S → ∀ θ ∈ B,
    ‖X q θ‖ₑ ≤ ENNReal.ofReal c * ‖X₁ q θ‖ₑ) :
    G.own B d X ≤ ENNReal.ofReal c * G.own B d X₁ :=
  G.own_le_of fun θ hθ v => (norm_scale ((G.face_mem v θ).mono fun q hq => h q hq.1 θ hθ) d).trans
    (mul_le_mul' le_rfl (G.le_own hθ v))

theorem own_mono (h : ∀ q : Event, q.1 ∈ Icc 0 S → ∀ θ ∈ B, ‖X q θ‖ₑ ≤ ‖X₁ q θ‖ₑ) :
    G.own B d X ≤ G.own B d X₁ :=
  G.own_le_of fun θ hθ v => (eLpNorm_mono_enorm_ae ((G.face_mem v θ).mono fun q hq =>
    h q hq.1 θ hθ)).trans (G.le_own hθ v)

variable [MeasurableSpace W₁] [BorelSpace W₁] [SecondCountableTopology W₁] [MeasurableSpace W₂]
    [BorelSpace W₂] [SecondCountableTopology W₂]

theorem face_strongly (hX : JointBorel S X₁) (v : ℝ) (θ : Sphere) :
    AEStronglyMeasurable (fun q => X₁ q θ) (G.face v θ) :=
  slab_strongly ((G.face_mem v θ).mono fun _ hq => hq.1) (hX.at_angle θ)

theorem own_split (h₁ : JointBorel S X₁) (h₂ : JointBorel S X₂) (hd : 1 ≤ d)
    (h : ∀ q : Event, q.1 ∈ Icc 0 S → ∀ θ ∈ B, ‖X q θ‖ₑ ≤ ‖X₁ q θ‖ₑ + ‖X₂ q θ‖ₑ) :
    G.own B d X ≤ G.own B d X₁ + G.own B d X₂ :=
  G.own_le_of fun θ hθ v => (norm_split (G.face_strongly h₁ v θ).enorm
    (G.face_strongly h₂ v θ).enorm ((G.face_mem v θ).mono fun q hq => h q hq.1 θ hθ) hd).trans
      (add_le_add ((eLpNorm_enorm _).trans_le (G.le_own hθ v))
        ((eLpNorm_enorm _).trans_le (G.le_own hθ v)))

/-- Hölder's inequality on every face. -/
theorem own_holder {a b : ℝ≥0∞} (hd : a⁻¹ + b⁻¹ = d⁻¹) (h₁ : JointBorel S X₁)
    (h₂ : JointBorel S X₂)
    (h : ∀ q : Event, q.1 ∈ Icc 0 S → ∀ θ ∈ B, ‖X q θ‖ₑ ≤ ‖X₁ q θ‖ₑ * ‖X₂ q θ‖ₑ) :
    G.own B d X ≤ G.own B a X₁ * G.own B b X₂ :=
  G.own_le_of fun θ hθ v => (eLpNorm_mono_enorm_ae (g := fun q => ‖X₁ q θ‖ₑ * ‖X₂ q θ‖ₑ)
    ((G.face_mem v θ).mono fun q hq => (h q hq.1 θ hθ).trans_eq (enorm_eq_self _).symm)).trans
      ((holder_nonnegative hd (G.face_strongly h₁ v θ).enorm (G.face_strongly h₂ v θ).enorm).trans
        (mul_le_mul' ((eLpNorm_enorm _).trans_le (G.le_own hθ v))
          ((eLpNorm_enorm _).trans_le (G.le_own hθ v))))

omit [NormedAddCommGroup W] [NormedAddCommGroup W₁] [NormedAddCommGroup W₂] in
/-- The own norm of a field is the one of its component array. -/
theorem own_array (e : SliceFrame G.slab) (C : CapField) :
    G.own B d (G.array e C) = G.own B d (G.size C) := by
  refine le_antisymm (G.own_mono fun q hq θ _ => ?_) (G.own_mono fun q hq θ _ => ?_)
  all_goals rw [Real.enorm_eq_ofReal (G.size_nonneg C q θ),← ofReal_norm,
    (G.array_norm hq e C θ θ).1]

end ChartedSlab

end Curvature.Aggregation.CapInputs
