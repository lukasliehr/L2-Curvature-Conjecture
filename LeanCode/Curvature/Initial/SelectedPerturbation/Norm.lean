import Curvature.Initial.SelectedPerturbation.Reflection

/-!
# Cartesian and round square sums

Take the Euclidean norm in the angular frame slots first. Then
take the Euclidean norm in the Cartesian entries. The triangle
inequality at both stages retains the factor √3 for three entries.
-/

open Filter MeasureTheory Metric Set Manifold
open scoped Matrix.Norms.Frobenius ContDiff Topology RealInnerProductSpace Real Manifold
noncomputable section

namespace Curvature.Initial.SelectedPerturbation
open Angular (Sphere Space planeAt)
open Parabolic.Graph (Field)
open CapArea (Frame frame)
open Inversion (Seed Sign p q)
open Optical.NormalData (plus minus signs)
open Sobolev (axis directional)
open Coercivity (radial jet square size)
open PhysicalVelocity (angular derivative correction)
open FIO.Coercivity (AnnularBound)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

variable {g h : Field} {u : Seed} {w : Sphere} {x : Space} {σ : Sign}
    {j n : ℕ} {a b C K ε : ℝ} {f : Sphere → ℝ}
local notation "I" => (ModelWithCorners.prod 𝓘(ℝ,Space) (𝓡 2))

private theorem sum_directional {b : Sphere → ℝ} (hf : Regular f) (hb : Regular b)
    (l : List Space) (hx : x ≠ 0) :
    directional l ((f+b) ∘ radial) x =
      directional l (f ∘ radial) x + directional l (b ∘ radial) x := by
  induction l generalizing x with
  | nil => rfl
  | cons v l ih =>
    have ho : IsOpen ({0} : Set Space)ᶜ := isClosed_singleton.isOpen_compl
    have hm := ho.mem_nhds (show x ∈ ({0} : Set Space)ᶜ from hx)
    have he : directional l ((f+b) ∘ radial) =ᶠ[𝓝 x]
        fun y => directional l (f ∘ radial) y + directional l (b ∘ radial) y :=
      (ho.eventually_mem (show x ∈ ({0} : Set Space)ᶜ from hx)).mono fun _ hy => ih hy
    have h₁ := ((ShellComposition.directional_smooth ho hf l).contDiffAt hm).differentiableAt
      (by simp)
    have h₂ := ((ShellComposition.directional_smooth ho hb l).contDiffAt hm).differentiableAt
      (by simp)
    change fderiv ℝ (directional l _) x v = _
    rw [he.fderiv_eq,fderiv_fun_add h₁ h₂,_root_.add_apply]
    rfl

def slots (f : Sphere → ℝ) (j : ℕ) (w : Sphere) : EuclideanSpace ℝ (Fin j → Fin 2) :=
  WithLp.toLp 2 (test f (frame w))

theorem norm_slots (f : Sphere → ℝ) (j : ℕ) (w : Sphere) :
    ‖slots f j w‖ = size f j w := by
  rw [← Real.sqrt_sq (norm_nonneg _),EuclideanSpace.real_norm_sq_eq]
  rfl

theorem size_add {b : Sphere → ℝ} (hf : Regular f) (hb : Regular b) (w : Sphere)
    (hj : j ≤ 2) : size (f+b) j w ≤ size f j w + size b j w := by
  have hh : Regular (f+b) := ContDiffOn.add hf hb
  have he : slots (f+b) j w = slots f j w + slots b j w := by
    refine PiLp.ext fun t => ?_
    change test (f+b) (frame w) t = test f (frame w) t + test b (frame w) t
    rw [test_eq hh _ _ hj,test_eq hf _ _ hj,test_eq hb _ _ hj]
    exact sum_directional hf hb _ (ne_zero_of_mem_unit_sphere _)
  rw [← norm_slots,← norm_slots,← norm_slots,he]
  exact norm_add_le ..

variable {ι : Type} [Fintype ι]

def normArray (F : Sphere → EuclideanSpace ℝ ι) (j : ℕ) (w : Sphere) :
    EuclideanSpace ℝ ι := WithLp.toLp 2 fun i => size (fun z => F z i) j w

theorem array_eq (F : Sphere → EuclideanSpace ℝ ι) (j : ℕ) (w : Sphere) :
    ‖normArray F j w‖ = angular F w j := by
  rw [← Real.sqrt_sq (norm_nonneg _),EuclideanSpace.real_norm_sq_eq]
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ => ?_)
  exact Real.sq_sqrt (Coercivity.square_nonneg ..)

theorem entries {U V : EuclideanSpace ℝ ι}
    (h : ∀ i, |U i| ≤ V i) : ‖U‖ ≤ ‖V‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_le_sum fun i _ => (sq_abs _).symm.trans_le
    (pow_le_pow_left₀ (abs_nonneg _) (h i) 2)

def diagonalArray (ι : Type) [Fintype ι] (C : ℝ) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun _ => C

theorem diagonal_norm (ι : Type) [Fintype ι] (hC : 0 ≤ C) :
    ‖diagonalArray ι C‖ = √(Fintype.card ι : ℝ) * C := by
  rw [← Real.sqrt_sq (norm_nonneg _),EuclideanSpace.real_norm_sq_eq]
  simp only [diagonalArray,WithLp.ofLp_toLp,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    Real.sqrt_mul (Nat.cast_nonneg _),Real.sqrt_sq hC]

theorem angular_bound {F : Sphere → EuclideanSpace ℝ ι} (hC : 0 ≤ C)
    (h : ∀ i, size (fun z => F z i) j w ≤ C) :
    angular F w j ≤ √(Fintype.card ι : ℝ) * C := by
  rw [← array_eq,← diagonal_norm ι hC]
  refine entries fun i => ?_
  rw [abs_of_nonneg (show 0 ≤ normArray F j w i from Real.sqrt_nonneg _)]
  exact h i

theorem angular_add {F G : Sphere → EuclideanSpace ℝ ι} (hC : 0 ≤ C)
    (h : ∀ i, size (fun z => F z i) j w ≤ C + size (fun z => G z i) j w) :
    angular F w j ≤ √(Fintype.card ι : ℝ) * C + angular G w j := by
  rw [← array_eq,← array_eq,← diagonal_norm ι hC]
  refine (entries ?_).trans (norm_add_le ..)
  intro i
  rw [abs_of_nonneg (show 0 ≤ normArray F j w i from Real.sqrt_nonneg _)]
  exact h i

end Curvature.Initial.SelectedPerturbation
