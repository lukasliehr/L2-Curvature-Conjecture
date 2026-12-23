import Curvature.Optical.AngularGeometry.ShearBound
import Curvature.Optical.PhaseSlab.Norms

/-!
# Observer lengths of angular derivatives

For the norms of `st:fd114-1:face`. The observer metric `g + 2T♭⊗T♭` has the orthonormal basis
`T, N, e₁, e₂` for every orthonormal screen pair. On screen tensors the observer length is the
induced norm. For a derivative `DY` the square sum over `L, B, e₁, e₂` does not depend on the pair
and dominates the square sum over an observer basis, where the first two terms enter with weight
one half since `T = (L+B)/2` and `N = (L-B)/2`.
-/

open Finset Module Manifold IsManifold
open scoped ContDiff Manifold
noncomputable section

namespace Curvature.Optical.FixedFace

open AngularGeometry AngularGeometry.NormalSlab AngularGeometry.PositivePhase
open Bel.Null (Index axis)
open Chart (Form)
open PhaseSlab (observer observer_apply vsize vsize_sq vsize_flat)

variable {J : Time.Domain} {E M G A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace A] [ChartedSpace G A]

section Vectors

variable (D : NormalSlab J E M) {p : ℝ × M}

theorem vsize_nonneg (X : ℝ × E) : 0 ≤ vsize D p X := Real.sqrt_nonneg _

variable (hp : p.1 ∈ J.carrier)
include hp

theorem vsize_smul (c : ℝ) (X : ℝ × E) : vsize D p (c • X) = |c| * vsize D p X := by
  have h : one (observer D p (c • X)) = c • one (observer D p X) :=
    ContinuousMultilinearMap.ext fun m => by
      change observer D p (c • X) (m 0) = c * observer D p X (m 0)
      rw [map_smul]
      rfl
  rw [vsize_flat D hp,vsize_flat D hp,h,PhaseSlab.size_smul]

theorem vsize_add (X Y : ℝ × E) : vsize D p (X + Y) ≤ vsize D p X + vsize D p Y := by
  have h : one (observer D p (X + Y)) = one (observer D p X) + one (observer D p Y) :=
    ContinuousMultilinearMap.ext fun m => by
      change observer D p (X + Y) (m 0) = observer D p X (m 0) + observer D p Y (m 0)
      rw [map_add]
      rfl
  rw [vsize_flat D hp,vsize_flat D hp,vsize_flat D hp,h]
  exact PhaseSlab.size_add D _ _

theorem vsize_neg (X : ℝ × E) : vsize D p (-X) = vsize D p X := by
  have h := vsize_smul D hp (-1) X
  rwa [neg_one_smul,abs_neg,abs_one,one_mul] at h

theorem vsize_sub (X Y : ℝ × E) : vsize D p (X - Y) ≤ vsize D p X + vsize D p Y := by
  rw [sub_eq_add_neg,← vsize_neg D hp Y]
  exact vsize_add D hp X (-Y)

/-- The parallelogram identity for observer lengths. -/
theorem vsize_parallelogram (X Y : ℝ × E) : vsize D p (X + Y) ^ 2 + vsize D p (X - Y) ^ 2 =
    2 * (vsize D p X ^ 2 + vsize D p Y ^ 2) := by
  simp only [vsize_sq D hp,map_add,map_sub,add_apply,sub_apply]
  ring

end Vectors

variable [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,G) ∞ A] {D : NormalSlab J E M} {O : Set A}
    {P : PositivePhase D G O} {p : ℝ × M} {θ : A} (hp : p.1 ∈ J.carrier) (hθ : θ ∈ O)

section Frame
include hp hθ

theorem vsize_N : vsize D p (P.N p θ) = 1 := by
  rw [vsize,observer_apply,show D.metric p (P.N p θ) (P.N p θ) = 1 from (P.laws hp hθ).NN,
    show D.metric p (D.T p) (P.N p θ) = 0 from (P.laws hp hθ).TN]
  norm_num

theorem vsize_L : vsize D p (P.L p θ) = √2 := by
  have hL := P.laws hp hθ
  have h : D.metric p (D.T p) (P.L p θ) = -1 := (hL.symm _ _).trans hL.LT
  rw [vsize,observer_apply,show D.metric p (P.L p θ) (P.L p θ) = 0 from hL.LL,h]
  norm_num

/-- The observer length of a screen vector is its metric length. -/
theorem vsize_screen {X : ℝ × E} (hX : P.proj p θ X = X) :
    vsize D p X = √(D.metric p X X) := by
  have h : D.metric p (D.T p) X = 0 := by
    rw [← hX]
    exact (P.laws hp hθ).T_pair X
  rw [vsize,observer_apply,h,mul_zero,mul_zero,add_zero]

/-- A frame of the slab adapted to the phase, with its orthonormal screen pair. -/
theorem observer_frame : ∃ b : Basis Slot ℝ (ℝ × E), b 0 = D.T p ∧ b 3 = P.N p θ ∧
    P.ScreenPair p θ (axis b) ∧ Observer.OrthoFrame (observer D p).toBilinForm b := by
  obtain ⟨b,hb⟩ := exists_frame (P := P) hp hθ (PhaseSlab.observerBasis D p).orientation
  refine ⟨b,hb.time,hb.normal,hb.screenPair hp hθ,fun i j => ?_⟩
  change observer D p (b i) (b j) = _
  rw [observer_apply,← hb.time,hb.pair,hb.pair,hb.pair]
  fin_cases i <;> fin_cases j <;> norm_num

/-- The vector of a screen covector. -/
theorem vsize_sharp {a : (ℝ × E) →L[ℝ] ℝ} (ha : ∀ X, a (P.proj p θ X) = a X) :
    vsize D p (D.sharp p a) = P.size p θ (one a) := by
  have hL := P.laws hp hθ
  obtain ⟨b,-,-,hb,-⟩ := observer_frame (P := P) hp hθ
  have hs : P.proj p θ (D.sharp p a) = D.sharp p a := hL.sharp_proj ha
  rw [vsize_screen hp hθ hs,hb.size_one hp hθ,hb.square hp hθ,hs]
  exact congrArg _ (hL.sharp_pair a _)

end Frame

section Tensors
include hp hθ

/-- The observer length of a covariant screen tensor is its induced norm. -/
theorem size_screen {r : ℕ} {F : (ℝ × E) [×r]→L[ℝ] ℝ}
    (hF : AngularGeometry.pull (P.proj p θ) F = F) : PhaseSlab.size D p F = P.size p θ F := by
  have hL := P.laws hp hθ
  obtain ⟨b,h₀,h₃,hb,ho⟩ := observer_frame (P := P) hp hθ
  let e : Index → Slot := ![1,2]
  have he : Function.Injective e := by decide
  have ha (a : Index) : axis b a = b (e a) := by fin_cases a <;> rfl
  rw [hb.size hp hθ,frameLength_eq,← Real.sqrt_sq (PhaseSlab.size_nonneg D F),
    PhaseSlab.size_sq D hp ho]
  refine congrArg _ (Eq.symm (Fintype.sum_of_injective (fun a : Fin r → Index => e ∘ a)
    he.comp_left _ _ (fun x hx => ?_) fun a => ?_))
  · have h : ∃ i, x i = 0 ∨ x i = 3 := by
      by_contra! h
      refine hx ⟨fun i => if x i = 1 then 0 else 1,funext fun i => ?_⟩
      have hi := h i
      change e (if x i = 1 then 0 else 1) = x i
      generalize x i = k at hi ⊢
      fin_cases k <;> simp_all [e]
    obtain ⟨i,hi⟩ := h
    have hz : P.proj p θ (b (x i)) = 0 := by
      rcases hi with hi | hi
      · rw [hi,h₀]
        exact hL.proj_T
      · rw [hi,h₃]
        exact hL.proj_N
    rw [← hF,AngularGeometry.pull_apply,F.map_coord_zero i hz,norm_zero,zero_pow two_ne_zero]
  · rw [Real.norm_eq_abs,sq_abs]
    exact congrArg (F · ^ 2) (funext fun i => ha (a i))

/-- The observer length of a screen covector is its induced norm. -/
theorem size_one_screen {a : (ℝ × E) →L[ℝ] ℝ} (ha : ∀ X, a (P.proj p θ X) = a X) :
    PhaseSlab.size D p (one a) = P.size p θ (one a) :=
  size_screen hp hθ (ContinuousMultilinearMap.ext fun m => ha (m 0))

/-- The observer length of a screen form is its induced norm. -/
theorem size_two_screen {S : Form (ℝ × E)} (h₁ : ∀ X Y, S (P.proj p θ X) Y = S X Y)
    (h₂ : ∀ X Y, S X (P.proj p θ Y) = S X Y) :
    PhaseSlab.size D p (two S) = P.size p θ (two S) :=
  size_screen hp hθ (ContinuousMultilinearMap.ext fun m => (h₁ (m 0) _).trans (h₂ _ (m 1)))

omit [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,G) ∞ A] hθ in
/-- The observer length of a product of covectors. -/
theorem size_product (a c : (ℝ × E) →L[ℝ] ℝ) : PhaseSlab.size D p (two (a.smulRight c)) =
    PhaseSlab.size D p (one a) * PhaseSlab.size D p (one c) := by
  have ho := PhaseSlab.observerBasis_ortho D hp
  refine (sq_eq_sq₀ (PhaseSlab.size_nonneg D _) (mul_nonneg (PhaseSlab.size_nonneg D _)
    (PhaseSlab.size_nonneg D _))).mp ?_
  rw [mul_pow,PhaseSlab.size_sq D hp ho,PhaseSlab.size_sq D hp ho,PhaseSlab.size_sq D hp ho]
  refine ((finTwoArrowEquiv (Fin 4)).sum_comp fun x => ‖a (PhaseSlab.observerBasis D p x.1) *
    c (PhaseSlab.observerBasis D p x.2)‖ ^ 2).trans ?_
  rw [Fintype.sum_prod_type' fun i j => ‖a (PhaseSlab.observerBasis D p i) *
    c (PhaseSlab.observerBasis D p j)‖ ^ 2]
  refine Eq.trans ?_ (congrArg₂ (· * ·)
    ((Equiv.funUnique (Fin 1) (Fin 4)).sum_comp fun i => ‖a (PhaseSlab.observerBasis D p i)‖ ^ 2)
    ((Equiv.funUnique (Fin 1) (Fin 4)).sum_comp
      fun i => ‖c (PhaseSlab.observerBasis D p i)‖ ^ 2)).symm
  rw [Finset.sum_mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [norm_mul,mul_pow]

/-- The covector of the normal has observer length one. -/
theorem size_normal : PhaseSlab.size D p (one (D.metric p (P.N p θ))) = 1 := by
  have h : D.metric p (P.N p θ) = observer D p (P.N p θ) := ContinuousLinearMap.ext fun X => by
    rw [observer_apply,show D.metric p (D.T p) (P.N p θ) = 0 from (P.laws hp hθ).TN,zero_mul,
      mul_zero,add_zero]
  rw [h,← vsize_flat D hp,vsize_N hp hθ]

end Tensors

/-! ### The length of a derivative -/

section Derivative

variable (P) in
/-- The length `|DY|` of a derivative over `L`, `B` and an orthonormal screen pair, with observer
lengths of the values. -/
def turnSize (p : ℝ × M) (θ : A) (A₀ : (ℝ × E) →L[ℝ] ℝ × E) : ℝ :=
  √(vsize D p (A₀ (P.L p θ)) ^ 2 + vsize D p (A₀ (P.B p θ)) ^ 2 +
    ∑ i, vsize D p (A₀ (P.somePair p θ i)) ^ 2)

variable (D) in
/-- The length `|DY|_obs` over observer orthonormal bases in both slots. -/
def turnObserver (p : ℝ × M) (A₀ : (ℝ × E) →L[ℝ] ℝ × E) : ℝ :=
  PhaseSlab.size D p (two ((observer D p).comp A₀))

omit [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,G) ∞ A] in
theorem turnSize_nonneg (A₀ : (ℝ × E) →L[ℝ] ℝ × E) : 0 ≤ turnSize P p θ A₀ := Real.sqrt_nonneg _

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem turnObserver_nonneg (A₀ : (ℝ × E) →L[ℝ] ℝ × E) : 0 ≤ turnObserver D p A₀ :=
  PhaseSlab.size_nonneg D _

include hp in
omit [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,G) ∞ A] in
/-- The square of a length of values over any observer orthonormal basis in the first slot. -/
theorem turnObserver_basis (A₀ : (ℝ × E) →L[ℝ] ℝ × E) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {b : Basis ι ℝ (ℝ × E)} (hb : Observer.OrthoFrame (observer D p).toBilinForm b) :
    turnObserver D p A₀ ^ 2 = ∑ i, vsize D p (A₀ (b i)) ^ 2 := by
  rw [turnObserver,PhaseSlab.size_sq D hp hb]
  refine ((finTwoArrowEquiv ι).sum_comp
    fun x => ‖observer D p (A₀ (b x.1)) (b x.2)‖ ^ 2).trans ?_
  rw [Fintype.sum_prod_type' fun i j => ‖observer D p (A₀ (b i)) (b j)‖ ^ 2]
  refine sum_congr rfl fun i _ => ?_
  rw [vsize_flat D hp,PhaseSlab.size_sq D hp hb]
  exact ((Equiv.funUnique (Fin 1) ι).sum_comp
    fun j => ‖observer D p (A₀ (b i)) (b j)‖ ^ 2).symm

include hp hθ

/-- The square sum of the values does not depend on the orthonormal screen pair. -/
theorem pair_sum {e f : Index → ℝ × E} (he : P.ScreenPair p θ e) (hf : P.ScreenPair p θ f)
    (A₀ : (ℝ × E) →L[ℝ] ℝ × E) :
    ∑ i, vsize D p (A₀ (e i)) ^ 2 = ∑ i, vsize D p (A₀ (f i)) ^ 2 := by
  have h (X : ℝ × E) : vsize D p X ^ 2 =
      ∑ j, (observer D p).flip (PhaseSlab.observerBasis D p j) X ^ 2 := by
    rw [vsize_flat D hp,PhaseSlab.size_sq D hp (PhaseSlab.observerBasis_ortho D hp)]
    refine ((Equiv.funUnique (Fin 1) (Fin 4)).sum_comp
      fun j => ‖observer D p X (PhaseSlab.observerBasis D p j)‖ ^ 2).trans ?_
    exact sum_congr rfl fun j _ => sq_abs _
  simp only [h]
  rw [sum_comm,sum_comm (s := univ (α := Index))]
  refine sum_congr rfl fun j _ => ?_
  exact (he.square hp hθ (((observer D p).flip (PhaseSlab.observerBasis D p j)).comp A₀)).trans
    (hf.square hp hθ (((observer D p).flip (PhaseSlab.observerBasis D p j)).comp A₀)).symm

/-- The length `|DY|` in any orthonormal screen pair. -/
theorem turnSize_sq {f : Index → ℝ × E} (hf : P.ScreenPair p θ f)
    (A₀ : (ℝ × E) →L[ℝ] ℝ × E) : turnSize P p θ A₀ ^ 2 =
      vsize D p (A₀ (P.L p θ)) ^ 2 + vsize D p (A₀ (P.B p θ)) ^ 2 +
        ∑ i, vsize D p (A₀ (f i)) ^ 2 := by
  have hs : P.ScreenPair p θ (P.somePair p θ) := by
    have he : ∃ e, P.ScreenPair p θ e := ⟨f,hf⟩
    rw [somePair,dif_pos he]
    exact he.choose_spec
  rw [turnSize,Real.sq_sqrt (by positivity),pair_sum hp hθ hs hf]

/-- With observer bases in both slots the terms of L and B are replaced by half their sum. -/
theorem turnObserver_sq {f : Index → ℝ × E} (hf : P.ScreenPair p θ f)
    (A₀ : (ℝ × E) →L[ℝ] ℝ × E) : turnObserver D p A₀ ^ 2 =
      (vsize D p (A₀ (P.L p θ)) ^ 2 + vsize D p (A₀ (P.B p θ)) ^ 2) / 2 +
        ∑ i, vsize D p (A₀ (f i)) ^ 2 := by
  obtain ⟨b,h₀,h₃,hb,ho⟩ := observer_frame (P := P) hp hθ
  have h : vsize D p (A₀ (P.L p θ)) ^ 2 + vsize D p (A₀ (P.B p θ)) ^ 2 =
      2 * (vsize D p (A₀ (D.T p)) ^ 2 + vsize D p (A₀ (P.N p θ)) ^ 2) := by
    rw [show P.L p θ = D.T p + P.N p θ from rfl,show P.B p θ = D.T p - P.N p θ from rfl,map_add,
      map_sub]
    exact vsize_parallelogram D hp _ _
  rw [turnObserver_basis hp A₀ ho,Fin.sum_univ_four,h₀,h₃,h,← pair_sum hp hθ hb hf,
    Fin.sum_univ_two]
  change _ + vsize D p (A₀ (b 1)) ^ 2 + vsize D p (A₀ (b 2)) ^ 2 + _ =
    _ + (vsize D p (A₀ (b 1)) ^ 2 + vsize D p (A₀ (b 2)) ^ 2)
  ring

/-- `|DY|_obs ≤ |DY|`. -/
theorem turnObserver_le (A₀ : (ℝ × E) →L[ℝ] ℝ × E) : turnObserver D p A₀ ≤ turnSize P p θ A₀ := by
  obtain ⟨b,-,-,hb,-⟩ := observer_frame (P := P) hp hθ
  refine (sq_le_sq₀ (turnObserver_nonneg A₀) (turnSize_nonneg A₀)).mp ?_
  rw [turnObserver_sq hp hθ hb,turnSize_sq hp hθ hb]
  have := sq_nonneg (vsize D p (A₀ (P.L p θ)))
  have := sq_nonneg (vsize D p (A₀ (P.B p θ)))
  linarith

/-- The length `|DY|` is at most the sum of the lengths of the values. -/
theorem turnSize_le {f : Index → ℝ × E} (hf : P.ScreenPair p θ f) (A₀ : (ℝ × E) →L[ℝ] ℝ × E) :
    turnSize P p θ A₀ ≤ vsize D p (A₀ (P.L p θ)) + vsize D p (A₀ (P.B p θ)) +
      ∑ i, vsize D p (A₀ (f i)) := by
  have hn (X : ℝ × E) : 0 ≤ vsize D p X := vsize_nonneg D X
  refine (sq_le_sq₀ (turnSize_nonneg A₀) (add_nonneg (add_nonneg (hn _) (hn _))
    (sum_nonneg fun i _ => hn _))).mp ?_
  rw [turnSize_sq hp hθ hf,Fin.sum_univ_two,Fin.sum_univ_two]
  have h₁ := hn (A₀ (P.L p θ))
  have h₂ := hn (A₀ (P.B p θ))
  have h₃ := hn (A₀ (f 0))
  have h₄ := hn (A₀ (f 1))
  nlinarith [mul_nonneg h₁ h₂,mul_nonneg h₁ h₃,mul_nonneg h₁ h₄,mul_nonneg h₂ h₃,
    mul_nonneg h₂ h₄,mul_nonneg h₃ h₄]

end Derivative

end Curvature.Optical.FixedFace
