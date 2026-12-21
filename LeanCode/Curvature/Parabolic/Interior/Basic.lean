import Curvature.Parabolic.Continuation.Maximum
import Curvature.Parabolic.Continuation.Ordered
import Curvature.Parabolic.Cutoffs

/-!
# The closed interior cylinders and differential operator

For `st:fd023-2:buffer-hessian`, both slots in the spatial
Hessian are ordered. An arbitrary real Hilbert target gives
the Euclidean norm for every finite array, with constants
independent of its number of entries.
-/

open Filter Metric Set
open scoped ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Parabolic.Interior

open Graph (Plane)
open Sobolev (Gradient classicalGradient axis)
open RicciCoordinates (form)

abbrev Event := ℝ × Plane

def Q (z : Event) (R : ℝ) : Set Event :=
  Icc (z.1-R^2) z.1 ×ˢ closedBall z.2 R

def Elliptic (A : RicciCoordinates.Mat 2) : Prop :=
  A.IsSymm ∧ ∀ v : Plane, (1/2:ℝ) * ‖v‖^2 ≤ form A v v ∧ form A v v ≤ 2 * ‖v‖^2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def D (P : Event → E) (x : Event) : Gradient 2 E :=
  classicalGradient (fun y => P (x.1,y)) x.2

def dt (P : Event → E) (x : Event) := fderiv ℝ P x (1,0)

def L (A : Event → RicciCoordinates.Mat 2) (V : Event → Plane) (P : Event → E) (x : Event) :=
  dt P x - (∑ i, ∑ j, A x i j • D (D P) x i j) - ∑ i, V x i • D P x i

structure Test (z : Event) (R K η σ : ℝ) (P : Event → E)
    (A : Event → RicciCoordinates.Mat 2) (V : Event → Plane) : Prop where
  pos : 0 < η
  small : η ≤ 1
  flag : σ = 0 ∨ σ = 1
  smooth : ∃ U : Set Event, IsOpen U ∧ Q z R ⊆ U ∧ ContDiffOn ℝ ∞ P U ∧
    ContDiffOn ℝ ∞ A U ∧ ContDiffOn ℝ ∞ V U
  elliptic : ∀ x ∈ Q z R, Elliptic (A x)
  drift : ∀ x ∈ Q z R, ‖V x‖ ≤ K * (1 + ‖D P x‖)
  value : ∀ x ∈ Q z R, ‖P x‖ ≤ K * η
  first : ∀ x ∈ Q z R, ‖L A V P x‖ ≤ K * (η + ‖D P x‖)
  second : ∀ x ∈ Q z R, ‖L A V (D P) x‖ ≤
    K * ((1 + σ * ‖D P x‖) * ‖D (D P) x‖ + η + ‖D P x‖ + σ * ‖D P x‖^3)

theorem compact (z : Event) (R : ℝ) : IsCompact (Q z R) :=
  isCompact_Icc.prod (isCompact_closedBall _ _)

theorem subset {r R : ℝ} (z : Event) (hr : 0 ≤ r) (hrR : r ≤ R) : Q z r ⊆ Q z R :=
  prod_mono (Icc_subset_Icc_left (sub_le_sub_left (pow_le_pow_left₀ hr hrR 2) _))
    (closedBall_subset_closedBall hrR)

theorem D_apply (P : Event → E) (x : Event) (i : Fin 2) :
    D P x i = fderiv ℝ (fun y => P (x.1,y)) x.2 (axis i) := rfl

theorem D_eq {P : Event → E} {x : Event} (hp : DifferentiableAt ℝ P x) (i : Fin 2) :
    D P x i = fderiv ℝ P x (0,axis i) :=
  DFunLike.congr_fun (hp.hasFDerivAt.comp x.2
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) x.1 x.2)).fderiv (axis i)

theorem D_smooth {P : Event → E} {U : Set Event} (ho : IsOpen U) (hp : ContDiffOn ℝ ∞ P U) :
    ContDiffOn ℝ ∞ (D P) U := by
  refine (contDiffOn_piLp 2).mpr fun i => ?_
  refine ((hp.fderiv_of_isOpen ho (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).clm_apply
    (contDiffOn_const (c := ((0:ℝ),axis i)))).congr ?_
  exact fun _ hx => D_eq ((hp.contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)) i

end Curvature.Parabolic.Interior
