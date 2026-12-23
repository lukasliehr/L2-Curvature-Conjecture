import Curvature.Aggregation.AngularProducts.Consequences
import Curvature.Aggregation.AngularSlots.FieldBorel
import Curvature.Aggregation.PrefixHeat.Regular
import Curvature.FIO.Face.SourceDerivative

/-!
# The symbols of the opposite caps

The table of Lemma `st:fd139-1:test-transport`. The symbol `T` on the second cap is `d_P f`, `Θf`,
`αf` or `d_P(Lf)` with `Θ = χ+k_P` and `α = ∇_N N`. These are screen tensors, extended to spatial
tensors by projection. The components in a Borel orthonormal frame of the slices are jointly Borel
in the point and the angle and have the metric length of the tensor.
-/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology
noncomputable section
set_option synthInstance.maxSize 3072

namespace Curvature.Aggregation.CapTransfer

open Angular (Space Sphere)
open CapInputs (JointBorel Slots)
open Dispersive.Rays (joint_chi joint_gradP)
open FIO.Face (prefixSource thetaLength thetaLength_nonneg turnLength turnLength_nonneg)
open Optical Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.NormalData (Event)
open TransportCap (SliceFrame joint_borel)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Initial.Annulus.Parameters A} {C : PrefixChoices p} {S η : ℝ}

/-- The rows of the table. The second symbol is `d_P f`, `Θf`, `αf` or `d_P(Lf)`. -/
inductive TestRow
  | gradient | shear | turn | rate

namespace TestRow

/-- The number of slots of the second symbol. -/
def slots : TestRow → ℕ
  | gradient => 1
  | shear => 2
  | turn => 1
  | rate => 1

/-- The factor `D` of the table. -/
def factor (η : ℝ) : TestRow → ℝ
  | gradient => 1
  | shear => η
  | turn => η
  | rate => 1

/-- The power `t` of the table. -/
def exponent : TestRow → ℝ
  | gradient => 5 / 12
  | shear => 5 / 12
  | turn => 5 / 12
  | rate => 1 / 3

variable (X : SignedPrefix C S η) (r : ℕ)

/-- The symbol `g` on the first cap, `G_ϖ = Lf + ϖ d f` in the first three rows and `f` in the last
one. -/
def first (ϖ : ℝ) : TestRow → Event → Sphere → ℝ
  | gradient => prefixSource X r ϖ
  | shear => prefixSource X r ϖ
  | turn => prefixSource X r ϖ
  | rate => X.f r

/-- The symbol `T` on the second cap as a spatial tensor. -/
def tensor : (s : TestRow) → Event → Sphere → Space [×s.slots]→L[ℝ] ℝ
  | gradient, q, θ => one (Canonical.screenD X.phase q θ fun q => X.f r q θ)
  | shear, q, θ => X.f r q θ • two (Canonical.Theta X.phase q θ)
  | turn, q, θ => X.f r q θ • one (X.datum.slab.slice q (Canonical.alpha X.phase q θ))
  | rate, q, θ => one (Canonical.screenD X.phase q θ fun q => X.symbolRate r q θ)

/-- The metric length `|T|`. -/
def length (s : TestRow) (q : Event) (θ : Sphere) : ℝ :=
  Canonical.len X.datum.slab q (s.tensor X r q θ)

/-- The components of `T` in an orthonormal frame of the slices. -/
def array (e : SliceFrame X.datum.slab) (s : TestRow) (q : Event) (θ : Sphere) : Slots s.slots :=
  WithLp.toLp 2 fun I => ((s.tensor X r q θ fun i => e.basis q (I i) : ℝ) : ℂ)

variable {X r}

theorem length_nonneg (s : TestRow) (q : Event) (θ : Sphere) : 0 ≤ s.length X r q θ :=
  Canonical.len_nonneg _

section Slab

variable {q : Event} (hq : q.1 ∈ Icc 0 S)
include hq

theorem array_norm (e : SliceFrame X.datum.slab) (s : TestRow) (θ : Sphere) :
    ‖s.array X r e q θ‖ = s.length X r q θ := by
  rw [length,Canonical.len_frame (D := X.datum.slab) hq (e.ortho q hq),EuclideanSpace.norm_eq]
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun I _ => ?_)
  exact congrArg (· ^ 2) (Complex.norm_real _)

private theorem scaled_length {n : ℕ} (a : ℝ) (B : Space [×n]→L[ℝ] ℝ) :
    Canonical.len X.datum.slab q (a • B) = Canonical.len X.datum.slab q B * |a| := by
  have hb := Canonical.sliceBasis_ortho (D := X.datum.slab) hq
  rw [Canonical.len_frame (D := X.datum.slab) hq hb,Canonical.len_frame (D := X.datum.slab) hq hb]
  have h1 (I : Fin n → Fin 3) :
      ‖(a • B) fun i => Canonical.sliceBasis X.datum.slab q (I i)‖ ^ 2 =
        ‖B fun i => Canonical.sliceBasis X.datum.slab q (I i)‖ ^ 2 * |a| ^ 2 := by
    rw [_root_.smul_apply,norm_smul,mul_pow,Real.norm_eq_abs a,mul_comm]
  simp only [h1]
  rw [← Finset.sum_mul,Real.sqrt_mul (Finset.sum_nonneg fun _ _ => by positivity),
    Real.sqrt_sq (abs_nonneg a)]

/-- `|d_P f|` in two orthonormal screen vectors. -/
theorem length_gradient (θ : Sphere) : gradient.length X r q θ =
    X.phase.size q θ (one (X.phase.gradP θ (fun q => X.f r q θ) q)) :=
  (X.charted.size_gradP hq θ _).symm

/-- `|d_P(Lf)|` is the length of `d_P G_ϖ` at `ϖ = 0`. -/
theorem length_rate (θ : Sphere) : rate.length X r q θ =
    X.phase.size q θ (one (X.phase.gradP θ (fun q => prefixSource X r 0 q θ) q)) := by
  have h1 : (fun q => prefixSource X r 0 q θ) = fun q => X.symbolRate r q θ := by
    funext q
    rw [prefixSource,zero_mul,add_zero]
    rfl
  rw [h1]
  exact (X.charted.size_gradP hq θ _).symm

/-- `|Θf| = |χ+k_P||f|`. -/
theorem length_shear (θ : Sphere) :
    shear.length X r q θ = thetaLength X.phase θ q * |X.f r q θ| := by
  refine (scaled_length hq _ _).trans (congrArg (· * |X.f r q θ|) ?_)
  exact (X.theta_length hq θ).1

/-- `|αf| = |∇_N N||f|`. -/
theorem length_turn (θ : Sphere) :
    turn.length X r q θ = turnLength X.phase θ q * |X.f r q θ| := by
  refine (scaled_length hq _ _).trans (congrArg (· * |X.f r q θ|) ?_)
  exact Canonical.len_lower (D := X.datum.slab) hq _

end Slab

/-! ### Borel measurability -/

/-- The components are jointly Borel in the point of the slab and the angle. -/
theorem array_borel (e : SliceFrame X.datum.slab) (s : TestRow) :
    JointBorel S (s.array X r e) := by
  have hd {f : Event → Sphere → ℝ} (hf : X.phase.JointFunction f) : JointBorel S fun q θ =>
      (WithLp.toLp 2 fun I => ((one (Canonical.screenD X.phase q θ fun q => f q θ)
        fun i => e.basis q (I i) : ℝ) : ℂ) : Slots 1) := by
    refine (X.charted.tensor_borel e (joint_gradP hf)).congr fun q hq θ => ?_
    ext I
    refine congrArg Complex.ofReal ?_
    change _ = diff (E := Space) X.time (fun q => f q θ) q
      (X.phase.proj q θ (0,e.basis q (I (0 : Fin 1))))
    rw [PhaseSlab.proj_slice]
    rfl
  have hf : JointBorel S (X.f r) := joint_borel (PrefixHeat.joint_symbol X r)
  have hm {n : ℕ} {T : Event → Sphere → Slots n} (hT : JointBorel S T) :
      JointBorel S fun q θ => (X.f r q θ : ℂ) • T q θ :=
    hf.comp₂ hT (Φ := fun x y => (x : ℂ) • y)
      ((Complex.measurable_ofReal.comp measurable_fst).smul measurable_snd)
  cases s with
  | gradient => exact hd (PrefixHeat.joint_symbol X r)
  | rate => exact hd (PrefixHeat.joint_symbolRate X r)
  | turn =>
    refine (hm (X.charted.array_borel e .alpha)).congr fun q _ θ => ?_
    ext I
    exact Complex.ofReal_mul _ _
  | shear =>
    have h1 := X.charted.tensor_borel e (joint_chi (P := X.phase))
    have h2 := X.charted.tensor_borel e (T := fun q θ => two (X.phase.jet q θ).eta)
      (.of fun _ hψ => ⟨_,fun _ hθ => PositivePhase.comp_eta hψ hθ⟩)
    refine (hm (h1.comp₂ h2 (Φ := fun x y => x + y) measurable_add)).congr fun q hq θ => ?_
    ext I
    refine (Complex.ofReal_mul _ _).trans (congrArg ((X.f r q θ : ℂ) * ·) ?_)
    refine Eq.trans (congrArg Complex.ofReal ?_) (Complex.ofReal_add _ _)
    have hp (W : Space) : (X.phase.jet q θ).proj ((0:ℝ),W) =
      ((0:ℝ),PhaseSlab.projN X.phase q θ W) := PhaseSlab.proj_slice X.phase W
    refine (X.theta_eq hq θ (e.basis q (I (0 : Fin 2))) (e.basis q (I (1 : Fin 2)))).trans ?_
    refine congrArg (Canonical.chi X.phase q θ _ _ + ·) ?_
    change _ = (X.phase.jet q θ).eta (0,e.basis q (I (0 : Fin 2))) (0,e.basis q (I (1 : Fin 2)))
    rw [Jet.eta_apply,hp,hp]
    rfl

/-- The lengths are jointly Borel. -/
theorem length_borel (s : TestRow) : JointBorel S (s.length X r) :=
  JointBorel.congr (Y := fun q θ => ‖s.array X r X.frame q θ‖)
    (measurable_norm.comp (s.array_borel X.frame)) fun _ hq θ => (array_norm hq X.frame s θ).symm

end TestRow

end Curvature.Aggregation.CapTransfer
