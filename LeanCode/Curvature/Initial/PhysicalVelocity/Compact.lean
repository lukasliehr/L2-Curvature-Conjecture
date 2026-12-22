import Curvature.Initial.PhysicalVelocity.Derivative
import Curvature.Initial.PhysicalVelocity.Coordinates

/-!
# Compact range of the rescaled parameters

For `st:physical-metric:word-transfer:estimate`, the spatial
partial of the column vanishes outside the affine radius. Inside
that radius the common weight dominates the small input size.
Consequently the normalized derivative state and its two angular
derivatives are bounded by constants depending only on A.
-/

open Filter MeasureTheory Set Metric
open scoped Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.PhysicalVelocity
open Angular (Sphere Space)
open CapArea (Frame chart Plane disk)
open Coercivity (smallDisk)
open Inversion (Seed Sign G q)
open Parabolic.Graph (Field)

def radius (A : ℝ) := 4 + vectorCost A

def rangeSet (A : ℝ) := domain (radius A) ×ˢ closedBall (0:State) (radius A)

theorem compact (A : ℝ) : IsCompact (rangeSet A) :=
  (domain_compact _).prod (isCompact_closedBall _ _)

def parameters (g h : Field) (u : Seed) (σ : Sign) (x : Space) (i : I) (w : Sphere) :=
  (state g h u σ w x,change g h u σ x i w)

namespace Outer
variable {g h : Field} {u : Seed} {A : ℝ} {σ : Sign} {ν : Sphere} {x : Space}
    (H : Outer A u σ) (D : Input g h u) (ha : 0 ≤ A) (hx : 3/4 ≤ ‖x‖)
include H D ha hx

theorem state_jet (b : Frame ν) :
    Jet (radius A) ((fun w => state g h u σ w x) ∘ chart b) :=
  (jet_const ((D.matrices_bound x).trans (le_add_of_nonneg_right (vectorCost_nonneg ha)))).prod
    ((H.q_jet D ha hx b).mono (le_add_of_nonneg_left (by norm_num)))

theorem change_jet (b : Frame ν) (i : I) :
    Jet (radius A) (change g h u σ x i ∘ chart b) := by
  have hh : Jet (radius A) (fun _ => matrixRate g h x i) :=
    jet_const ((D.matrixRate_bound x i).trans (by have := vectorCost_nonneg ha; unfold radius; linarith))
  refine hh.prod (g := fun y => ratio g h x • dq u σ x (chart b y) i) ?_
  rcases le_or_gt ‖x‖ (3/2) with hl|hl
  · refine ((H.dq_jet D ha hx b i).scale (ratio g h x)).mono ?_
    rw [Real.norm_of_nonneg (ratio_nonneg ..)]
    exact (mul_le_of_le_one_left (vectorCost_nonneg ha) (ratio_le _ _ hl)).trans
      (le_add_of_nonneg_left (by norm_num))
  simp only [D.flat_dq σ hl,smul_zero]
  exact jet_const (by rw [norm_zero]; unfold radius; have := vectorCost_nonneg ha; positivity)

theorem parameter_jet (b : Frame ν) (i : I) :
    Jet (radius A) (parameters g h u σ x i ∘ chart b) :=
  (H.state_jet D ha hx b).prod (H.change_jet D ha hx b i)

theorem maps (b : Frame ν) (i : I) :
    MapsTo (parameters g h u σ x i ∘ chart b) smallDisk (rangeSet A) := by
  intro y hy
  have hv := (H.length x hx (chart b y)).1
  refine ⟨⟨⟨mem_closedBall_zero_iff.mpr ((H.state_jet D ha hx b).value y hy),?_⟩,?_⟩,
    mem_closedBall_zero_iff.mpr ((H.change_jet D ha hx b i).value y hy)⟩
  · exact lower_form (Y := G g x) ((D.first_near x).trans
      (D.d_le.trans (by norm_num))) hv
  · exact lower_form (Y := G h x) ((D.second_near x).trans (by linarith [D.d_le])) hv

end Outer

abbrev Index := Option (Option I)

def profile : Index → State × State → ℂ
  | none => fun s => (slope s : ℂ)
  | some none => fun s => (coeff s.1 : ℂ)
  | some (some i) => fun s => (coeff s.1 : ℂ) * (s.1.2 i : ℂ)

theorem profile_smooth {s : State × State} (hs : valid s.1) (k : Index) :
    ContDiffAt ℝ ∞ (profile k) s := by
  have hc : ContDiffAt ℝ ∞ (fun z : State × State => (coeff z.1 : ℂ)) s :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp s ((coeff_smooth hs).comp s contDiffAt_fst)
  rcases k with _|(_|i)
  · exact Complex.ofRealCLM.contDiff.contDiffAt.comp s (slope_smooth hs)
  · exact hc
  exact hc.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp s
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp s contDiffAt_fst.snd))

set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

def BoundedProfile (A C : ℝ) (k : Index) : Prop :=
  ∀ {g h : Field} {u : Seed} {σ : Sign} {ν : Sphere} {x : Space},
    Input g h u → Outer A u σ → 3/4 ≤ ‖x‖ → ∀ (b : Frame ν) (i : I),
    Jet C (profile k ∘ (parameters g h u σ x i ∘ chart b))

private theorem uniform_one {A : ℝ} (ha : 0 ≤ A) (k : Index) :
    ∃ C : ℝ, 1 ≤ C ∧ BoundedProfile A C k := by
  have hp : 0 ≤ radius A := add_nonneg (by norm_num) (vectorCost_nonneg ha)
  have he : ∀ s ∈ rangeSet A, ContDiffAt ℝ ∞ (profile k) s :=
    fun s hs => profile_smooth (s := s) (domain_valid hs.1) k
  obtain ⟨C,hC,hh⟩ := uniform_comp (compact A) he hp
  refine ⟨C,hC,?_⟩
  intro g h u σ ν x D H hx b i
  apply hh _ (H.parameter_jet D ha hx b i) (H.maps D ha hx b i)
  intro y _
  exact profile_smooth (s := parameters g h u σ x i (chart b y))
    (D.state_valid σ (chart b y) x) k

theorem uniform_profile {A : ℝ} (ha : 0 ≤ A) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {g h : Field} {u : Seed} {σ : Sign} {ν : Sphere} {x : Space},
      Input g h u → Outer A u σ → 3/4 ≤ ‖x‖ → ∀ (b : Frame ν) (i : I) (k : Index),
      Jet C (profile k ∘ (parameters g h u σ x i ∘ chart b)) := by
  choose C hC hh using uniform_one ha
  have hc (k : Index) : 0 ≤ C k := zero_le_one.trans (hC k)
  refine ⟨1 + ∑ k, C k,le_add_of_nonneg_right (Finset.sum_nonneg fun k _ => hc k),?_⟩
  intro g h u σ ν x D H hx b i k
  exact (hh k D H hx b i).mono
    ((Finset.single_le_sum (f := C) (fun j _ => hc j) (Finset.mem_univ k)).trans
      (le_add_of_nonneg_left zero_le_one))

end Curvature.Initial.PhysicalVelocity
