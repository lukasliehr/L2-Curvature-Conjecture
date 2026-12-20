import Curvature.DivCurl.Components.Decomposition
import Curvature.Hypersurface.Momentum

/-!
# Components on a maximal vacuum slice in adapted coordinates

`st:weighted-divcurl:components` in the open chart produced by the local
extension. Only the Ricci tensor at the point of the original slice must
vanish. The mean is required to vanish along the slice near the point.
-/

noncomputable section

open Module Filter
open scoped Topology

namespace Curvature.DivCurl
open Chart Hypersurface

/-- All conclusions in the same orthonormal basis. The last slot in the
single-normal formula is timelike, and the derivative slot of `D` is first. -/
structure ComponentEquations (R : Components) (S : FourArray Spatial)
    (Ric k : Block) (D : ThreeArray Spatial) (scal : ℝ) : Prop where
  symmetry : PairSymm R
  divergence (l : Spatial) : ∑ i, D i i l = 0
  scalar : scal = blockNorm k ^ 2
  electric (j l : Spatial) : R 0 j.succ 0 l.succ = Ric j l - (k * k) j l
  singleNormal (i j l : Spatial) :
    R i.succ j.succ l.succ 0 = -(D i j l - D j i l)
  gauss (i j p l : Spatial) :
    R i.succ j.succ p.succ l.succ = S i j p l + k i p * k j l - k i l * k j p

namespace ComponentEquations
variable {R : Components} {S : FourArray Spatial} {Ric k : Block}
    {D : ThreeArray Spatial} {scal : ℝ} (h : ComponentEquations R S Ric k D scal)

include h

theorem norm_sq : spacetimeNorm R ^ 2 =
    4 * blockNorm (Ric - k * k) ^ 2 +
    4 * threeNorm (fun i j l ↦ D i j l - D j i l) ^ 2 +
    spatialNorm (spatialBlock R) ^ 2 :=
  spacetimeNorm_decomposition R _ _ h.symmetry h.electric h.singleNormal

theorem norm_bounds :
    blockNorm (Ric - k * k) ≤ spacetimeNorm R ∧
    threeNorm (fun i j l ↦ D i j l - D j i l) ≤ spacetimeNorm R := by
  have he : Ric - k * k = WeylArray.E R := (Matrix.ext h.electric).symm
  have hc : (fun i j l ↦ D i j l - D j i l) = codazziBlock R := by
    funext i j l
    rw [codazziBlock, h.singleNormal, neg_neg]
  rw [he, hc]
  constructor
  · linarith only [electric_bound R h.symmetry, spacetimeNorm_nonneg R]
  · linarith only [codazzi_bound R h.symmetry, spacetimeNorm_nonneg R]

theorem ricci_le : blockNorm Ric ≤ spacetimeNorm R / 2 + blockNorm k ^ 2 :=
  ricci_bound R Ric k h.symmetry h.electric

end ComponentEquations

namespace Local
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (s : Slice E F)
    (x : E) (e : Basis Spatial ℝ E)

/-- `0` is the chosen normal, `j.succ` the image of the j-th spatial vector. -/
def frame (a : Slot) : F := Fin.cases (s.N x) (fun j ↦ s.L (e j)) a

@[simp] theorem frame_zero : frame s x e 0 = s.N x := rfl
@[simp] theorem frame_succ (j : Spatial) : frame s x e j.succ = s.L (e j) := by
  simp [frame]

def ambient : Components := fun a b c d ↦
  curvatureValue s.g (s.L x) (frame s x e a) (frame s x e b) (frame s x e c) (frame s x e d)

def intrinsic : FourArray Spatial := fun i j p l ↦ curvatureValue s.h x (e i) (e j) (e p) (e l)

def second : Block := Matrix.of fun i j ↦ s.b x (e i) (e j)

def derivative : ThreeArray Spatial := fun i j l ↦ s.db x (e i) (e j) (e l)

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

def ricciBlock : Block := Matrix.of fun i j ↦ ricci s.h x (e i) (e j)

omit [FiniteDimensional ℝ E] in
theorem pair_symmetry (hx : x ∈ s.U) : PairSymm (ambient s x e) := by
  letI := FiniteDimensional.complete ℝ F
  exact ⟨⟨fun _ _ _ _ ↦ curvatureValue_swap_first _ _ _ _ _ _,
    fun _ _ _ _ ↦ s.ambient.curvatureValue_swap_last (s.maps hx) _ _ _ _⟩,
    fun _ _ _ _ ↦ s.ambient.pair_symmetry (s.maps hx) _ _ _ _⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- The spatial frame and normal used for the trace are a basis of the
ambient space, with the timelike direction at zero. -/
theorem frame_basis (hx : x ∈ s.U) (hε : s.ε = -1)
    (he : ∀ i j, s.h x (e i) (e j) = if i = j then 1 else 0) :
    ∃ B : Basis Slot ℝ F, ⇑B = frame s x e ∧
      Observer.LorentzFrame (s.g (s.L x)).toBilinForm B 0 := by
  obtain ⟨A, hN, hL, hA⟩ := s.adapted_basis hx e he
  let B := A.reindex (finSuccEquiv 3).symm
  have hB : ⇑B = frame s x e := by
    funext i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp [B, hN]
    · simp [B, hL]
  refine ⟨B, hB, fun i j ↦ ?_⟩
  rw [ContinuousLinearMap.toBilinForm_apply, hB]
  refine Fin.cases ?_ (fun a ↦ ?_) i <;> refine Fin.cases ?_ (fun b ↦ ?_) j
  · simp [s.unit x hx, hε]
  · simp [s.normal x hx, (Fin.succ_ne_zero b).symm]
  · simp [s.normal_right hx]
  · simp [← s.induced x hx, he]

/-- At the point in the chart all three identities use the *same*
ambient and induced metric, chosen normal and tangent basis. -/
theorem components (hx : x ∈ s.U) (hε : s.ε = -1)
    (he : ∀ i j, s.h x (e i) (e j) = if i = j then 1 else 0)
    (hmax : s.mean =ᶠ[𝓝 x] fun _ ↦ 0)
    (hvac : ∀ u v, ricci s.g (s.L x) u v = 0) :
    ComponentEquations (ambient s x e) (intrinsic s x e) (ricciBlock s x e)
      (second s x e) (derivative s x e) (scalarCurvature s.h x) := by
  have h0 : s.mean x = 0 := hmax.eq_of_nhds
  have hd : fderiv ℝ s.mean x = 0 := by rw [hmax.fderiv_eq]; simp
  have hs : scalarCurvature s.g (s.L x) = 0 := by
    rw [s.ambient_scalar_sum hx e he]
    simp [hvac]
  refine ⟨pair_symmetry s x e hx, fun l ↦ ?_, ?_, fun j l ↦ ?_, fun i j l ↦ ?_,
    fun i j p l ↦ ?_⟩
  · have h := s.momentum hx e he (e l)
    rw [s.divergence_eq_sum hx e he, hd, hvac, zero_apply, sub_zero, mul_zero] at h
    exact h
  · have h := s.signed_scalar hx
    rw [hε, h0, hs, hvac, s.normSq_eq_sum hx e he (s.b_symm hx)] at h
    rw [blockNorm_sq]
    simp only [second, Matrix.of_apply]
    linarith only [h]
  · have h := s.signed_ricci hx (e j) (e l)
    rw [hε, h0, hvac, s.b_shape_sum hx e he] at h
    have hprod : (second s x e * second s x e) j l =
        ∑ i, s.b x (e l) (e i) * s.b x (e j) (e i) := by
      rw [Matrix.mul_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by
        simp only [second, Matrix.of_apply]
        rw [s.b_symm hx (e i), mul_comm]
    rw [hprod]
    simp only [ambient, frame_zero, frame_succ, ricciBlock, Matrix.of_apply]
    unfold Slice.electric at h
    linarith only [h]
  · simp only [ambient, frame_succ, frame_zero, derivative]
    rw [s.codazzi hx, hε, neg_one_mul]
  · simp only [ambient, frame_succ, intrinsic, second, Matrix.of_apply]
    rw [s.gauss hx, hε]
    ring

end Local
end Curvature.DivCurl
