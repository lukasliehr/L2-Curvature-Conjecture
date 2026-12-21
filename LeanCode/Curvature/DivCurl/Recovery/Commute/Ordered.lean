import Curvature.DivCurl.Recovery.Commute.Basis
import Curvature.DivCurl.Notation.Geometry
import Curvature.Introduction.Size.Jets
import Curvature.Tensor.Derivative.Inverse

/-!
# Ordered differentiation of component identities

For `st:a21-intrinsic-recovery:bounds`, use one frame parallel to first
order for all factors. The frame can start in any prescribed basis.
In particular its values away from the centre need not be orthonormal,
so metric traces keep both indices of the parallel inverse metric.
-/

open Filter Module Set IsManifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace Curvature.DivCurl.Recovery.Commute
open Tensor
open Harmonic (X)

local notation "I₀" => 𝓘(ℝ, X)

abbrev Based (M : Type*) [TopologicalSpace M] [ChartedSpace X M] :=
  Σ p : M, Basis Spatial ℝ (TangentSpace I₀ p)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold 𝓘(ℝ, X) ∞ M]
    {g : BilinearField 𝓘(ℝ, X) M} {hg : IsRiemannian 𝓘(ℝ, X) g} {r s : ℕ}

def entry (F : Field X M r s) (I : Fin r → Spatial) (J : Fin s → Spatial) (x : Based M) : ℝ :=
  components x.2 r s (F x.1) (I,J)

/-- The directions are labels in the moving frame itself. -/
structure Parallel (hg : IsRiemannian I₀ g) (x : Based M) (a : Spatial)
    (γ : ℝ → Based M) : Prop where
  start : γ 0 = x
  deriv : ∀ {r s : ℕ} {F : Field X M r s}, RegularOn Initial.basis ∞ F univ →
    ∀ I J, HasDerivAt (fun t => entry F I J (γ t))
      (entry (covariantDerivative Initial.basis hg.toSmoothMetric F) I (Fin.cons a J) x) 0

theorem parallel_exists (hg : IsRiemannian I₀ g) (x : Based M) (a : Spatial) :
    ∃ γ, Parallel hg x a γ := by
  classical
  obtain ⟨p,e⟩ := x
  let c := e.map (modelDirection X p).toLinearEquiv
  let Y : TangentField X M := Pi.single p (e a)
  have he : preferred c p = e := by
    ext1 i
    exact (modelDirection X p).symm_apply_apply _
  let P (t : ℝ) (x : Based M) := ∀ (r s : ℕ) (F : Field X M r s) I J,
    movingEntries c g Y p F I J t = entry F I J x
  have hP : ∀ᶠ t in 𝓝 0, ∃ x, P t x := by
    filter_upwards [moving_basis c g Y isOpen_univ (mem_univ p)] with t ht
    obtain ⟨q,_,B,_,hB⟩ := ht
    exact ⟨⟨q,B⟩,hB⟩
  let x : Based M := ⟨p,e⟩
  let γ (t : ℝ) := if t = 0 then x else if h : ∃ y, P t y then h.choose else x
  have hγ : ∀ᶠ t in 𝓝 0, P t (γ t) := by
    filter_upwards [hP] with t ht
    by_cases h : t = 0
    · subst t
      simp only [γ, if_true]
      intro r s F I J
      rw [moving_zero,he]
      rfl
    · simp only [γ, if_neg h, dif_pos ht]
      exact ht.choose_spec
  refine ⟨γ, by simp [γ,x], ?_⟩
  intro r s F hF I J
  have hd := moving_derivative hg.toSmoothMetric Y isOpen_univ (mem_univ p)
    (hF.changeBasis c) I J
  rw [covAlong, ← covariantDerivative_insert, covariantDerivative_changeBasis _ hF,
    he, show Y p = e a by simp [Y], insert_basis] at hd
  exact hd.congr_of_eventuallyEq (hγ.mono fun t ht => (ht _ _ F I J).symm)

/-- Components of derivatives of all orders, indexed by ordered lists
of frame labels with the newest direction first. -/
def Ordered (hg : IsRiemannian I₀ g) (A : List Spatial → Based M → ℝ) : Prop :=
  ∀ (L : List Spatial) (x : Based M) (a : Spatial) (γ : ℝ → Based M),
    Parallel hg x a γ → HasDerivAt (fun t => A L (γ t)) (A (a::L) x) 0

variable {A B : List Spatial → Based M → ℝ}

theorem Ordered.eq (hA : Ordered hg A) (hB : Ordered hg B)
    (he : ∀ x, A [] x = B [] x) : ∀ L x, A L x = B L x := by
  intro L
  induction L with
  | nil => exact he
  | cons a L ih =>
    intro x
    obtain ⟨γ,hγ⟩ := parallel_exists hg x a
    exact ((hA L x a γ hγ).congr_of_eventuallyEq
      (.of_forall fun t => (ih (γ t)).symm)).unique (hB L x a γ hγ)

theorem Ordered.append (hA : Ordered hg A) (R : List Spatial) :
    Ordered hg (fun L => A (L ++ R)) :=
  fun L => hA (L ++ R)

theorem Ordered.add (hA : Ordered hg A) (hB : Ordered hg B) :
    Ordered hg (fun L x => A L x + B L x) :=
  fun L x a γ h => (hA L x a γ h).add (hB L x a γ h)

theorem Ordered.sub (hA : Ordered hg A) (hB : Ordered hg B) :
    Ordered hg (fun L x => A L x - B L x) :=
  fun L x a γ h => (hA L x a γ h).sub (hB L x a γ h)

theorem Ordered.neg (hA : Ordered hg A) :
    Ordered hg (fun L x => -A L x) :=
  fun L x a γ h => (hA L x a γ h).neg

theorem ordered_zero (hg : IsRiemannian I₀ g) : Ordered hg (fun _ _ => 0) :=
  fun _ _ _ _ _ => hasDerivAt_const _ _

theorem ordered_sum {ι : Type*} [Fintype ι] {A : ι → List Spatial → Based M → ℝ}
    (hA : ∀ i, Ordered hg (A i)) :
    Ordered hg (fun L x => ∑ i, A i L x) :=
  fun L x a γ h => HasDerivAt.fun_sum fun i _ => hA i L x a γ h

def inv (hg : IsRiemannian I₀ g) (i j : Spatial) :=
  entry hg.inverseTensorField ![i,j] Fin.elim0

theorem Ordered.inv_mul (hA : Ordered hg A) (i j : Spatial) :
    Ordered hg (fun L x => inv hg i j x * A L x) := by
  intro L x a γ h
  have hd := h.deriv (hg.smooth_inverseTensorField Initial.basis) ![i,j] Fin.elim0
  rw [covariantDerivative_inverse] at hd
  have hz : entry (0 : Field X M 2 1) ![i,j] (Fin.cons a Fin.elim0) x = 0 := by
    simp [entry]
  rw [hz] at hd
  simpa only [zero_mul,zero_add,h.start] using! hd.mul (hA L x a γ h)

end Curvature.DivCurl.Recovery.Commute
