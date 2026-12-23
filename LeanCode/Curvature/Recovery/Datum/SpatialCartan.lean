import Curvature.Connection.Cartan
import Curvature.Connection.Cartan.Bracket
import Curvature.Connection.Curl.VacuumAlgebra
import Curvature.Recovery.Datum.CurlCorrection

/-!
# Recovery of the spatial connection and the curvature on a leaf

Lemma `st:fd175-1:spatial-cartan`. In a vacuum the curvature matrices are a fixed linear image of
`dA` and `A ⊗ A`, by the Cartan identity for the spatial components and the electric identity for
the mixed components. Together with `A = curl B + E₀` this gives `X + Y ≤ C (Z + η (D_m + U))`, and
the adjacent norm estimate absorbs `η U`.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Topology Curvature.Optical.FixedFace
noncomputable section

universe u₁ u₂ u₃ u₄

namespace Curvature.Recovery

open Connection (Mat Setting SpatialArray electricMap ev evm)
open Leafwise (size exponent_two)
open Optical.FixedFace (Dominated)

/-! ### The curvature as a linear image -/

section Maps

/-- The spatial components of the curvature in terms of `dA` and `A ⊗ A`. -/
def cartanMap : ((Fin 3 × Fin 3 × Fin 4 × Fin 4) ⊕ (Fin 3 × Fin 4 × Fin 4) × Fin 3 × Fin 4 × Fin 4 →
    ℝ) →ₗ[ℝ] Fin 3 × Fin 3 × Fin 4 × Fin 4 → ℝ where
  toFun v a := v (.inl (a.1,a.2.1,a.2.2)) - v (.inl (a.2.1,a.1,a.2.2)) -
    ∑ l : Fin 3, (v (.inr ((a.1,l.succ,a.2.1.succ),l,a.2.2)) -
      v (.inr ((a.2.1,l.succ,a.1.succ),l,a.2.2))) +
    ∑ k : Fin 4, (v (.inr ((a.1,a.2.2.1,k),a.2.1,k,a.2.2.2)) -
      v (.inr ((a.2.1,a.2.2.1,k),a.1,k,a.2.2.2)))
  map_add' v w := funext fun a => by
    simp only [Pi.add_apply,Finset.sum_sub_distrib,Finset.sum_add_distrib]
    ring
  map_smul' c v := funext fun a => by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.sum_sub_distrib,
      ← Finset.mul_sum]
    ring

/-- An array of matrices from its entries. -/
def spatialArray : (Fin 3 × Fin 3 × Fin 4 × Fin 4 → ℝ) →ₗ[ℝ] SpatialArray where
  toFun v s u := Matrix.of fun α β => v (s,u,α,β)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- An entry of `F_0j` in terms of the spatial components. -/
def electricEntry (j : Fin 3) (b : Fin 4 × Fin 4) :
    (Fin 3 × Fin 3 × Fin 4 × Fin 4 → ℝ) →ₗ[ℝ] ℝ :=
  Matrix.entryLinearMap ℝ ℝ b.1 b.2 ∘ₗ electricMap j ∘ₗ spatialArray

/-- All curvature matrices in terms of the spatial components in a vacuum. -/
def vacuumMap : (Fin 3 × Fin 3 × Fin 4 × Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 × Fin 4) × Fin 4 × Fin 4 → ℝ :=
  LinearMap.pi fun a => Fin.cases (motive := fun _ => _)
    (Fin.cases (motive := fun _ => _) 0 (fun j => electricEntry j a.2) a.1.2)
    (fun i => Fin.cases (motive := fun _ => _) (-electricEntry i a.2)
      (fun j => LinearMap.proj (i,j,a.2)) a.1.2) a.1.1

end Maps

section Slab

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  (C : Setting I g t)

/-- The spatial components `F_sp` as one array. -/
def spatialCurvature (p : M) (a : Fin 3 × Fin 3 × Fin 4 × Fin 4) : ℝ :=
  C.F a.1.succ a.2.1.succ p a.2.2.1 a.2.2.2

/-- The spatial Cartan identity. -/
theorem spatial_projection : spatialCurvature C = fun p => cartanMap
    (joined (grad C (spatialField C)) (tensorField (spatialField C) (spatialField C)) p) := by
  funext p ⟨i,j,α,β⟩
  change C.F i.succ j.succ p α β = _
  rw [C.cartan_frame,Fin.sum_univ_succ (f := fun l => C.structureCoeff i.succ j.succ l p • C.A l p),
    (C.spatial_structure i j p).1,zero_smul,zero_add]
  simp only [(C.spatial_structure i j p).2,Connection.comm,Matrix.add_apply,Matrix.sub_apply,
    Matrix.sum_apply,Matrix.smul_apply,Matrix.mul_apply,smul_eq_mul,sub_mul,
    ← Finset.sum_sub_distrib]
  rfl

variable {C}

theorem curvature_swap (μ ν : Fin 4) (p : M) : C.F μ ν p = -C.F ν μ p := by
  have h := congrArg (evm I p) (C.algebra.F_skew μ ν)
  rwa [map_neg,C.evm_F,C.evm_F] at h

theorem curvature_diagonal (μ : Fin 4) (p : M) : C.F μ μ p = 0 := by
  have h := congrArg (evm I p) (C.algebra.F_self μ)
  rwa [map_zero,C.evm_F] at h

/-- The curvature matrices are a fixed linear image of `F_sp`. -/
theorem vacuum_projection (hv : C.metric.Vacuum) :
    curvatureField C = fun p => vacuumMap (spatialCurvature C p) := by
  have h (j : Fin 3) (p : M) (α β : Fin 4) :
      C.F 0 j.succ p α β = electricEntry j (α,β) (spatialCurvature C p) :=
    congrArg (fun U : Mat => U α β) (C.electric_recovery j hv p)
  funext p ⟨⟨μ,ν⟩,α,β⟩
  change C.F μ ν p α β = _
  refine Fin.cases ?_ (fun i => ?_) μ <;> refine Fin.cases ?_ (fun j => ?_) ν
  · rw [curvature_diagonal]
    rfl
  · exact h j p α β
  · rw [curvature_swap]
    exact congrArg Neg.neg (h i p α β)
  · rfl

end Slab

/-! ### The rows on the leaves -/

namespace SpatialLeaf

variable {Λ : SpatialConstants} {m : ℕ}

section Products

variable {ι ι' : Type*} [Fintype ι] [Fintype ι']
  {U : ∀ x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m, x.M → ι → ℝ}
  {V : ∀ x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m, x.M → ι' → ℝ}
  (hU : ∀ x, SmoothArray x.I (U x)) (hV : ∀ x, SmoothArray x.I (V x))
include hU hV

/-- `∑ |d^rU| |d^sV|` over `r + s = m` in `L²` for fields of the size `η` in `L⁶`. The factors have
the exponents `(6,3)`, and `(3,6)` if all derivatives fall on `U`. -/
theorem quadratic_small (hm : 1 ≤ m)
    (hU₀ : (fun x : SpatialLeaf Λ m => x.jets 6 0 (U x)) ≲ fun x => ENNReal.ofReal x.η)
    (hV₀ : (fun x : SpatialLeaf Λ m => x.jets 6 0 (V x)) ≲ fun x => ENNReal.ofReal x.η)
    (hU₁ : ∀ i < m, (fun x : SpatialLeaf Λ m => x.jets 6 i (U x)) ≲ fun x => x.Q i)
    (hV₁ : ∀ i, 1 ≤ i → i < m → (fun x : SpatialLeaf Λ m => x.jets 3 i (V x)) ≲ fun x => x.Q i)
    (hU₂ : (fun x : SpatialLeaf Λ m => x.jets 3 m (U x)) ≲ lowSize)
    (hV₂ : (fun x : SpatialLeaf Λ m => x.jets 3 m (V x)) ≲ lowSize) :
    size (fun x : SpatialLeaf Λ m => x.measure) 2 (quadratic m U V) ≲ smallSize := by
  have rU := jetLength_regular hU
  have rV := jetLength_regular hV
  have hx : (6:ℝ≥0∞)⁻¹ + 3⁻¹ = 2⁻¹ :=
    exponent_two (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hx' : (3:ℝ≥0∞)⁻¹ + 6⁻¹ = 2⁻¹ := (add_comm _ _).trans hx
  refine quadratic_size hU hV (by norm_num) fun ⟨r,s⟩ he => ?_
  have he : r + s = m := Finset.mem_antidiagonal.mp he
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · obtain rfl : s = m := by omega
    exact Leafwise.size_mul hx (rU 0) (rV s) (jets_size hU₀) (jets_size hV₂)
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · obtain rfl : r = m := by omega
    exact (Leafwise.size_mul hx' (rU r) (rV 0) (jets_size hU₂) (jets_size hV₀)).trans
      (.of_le fun _ => (mul_comm _ _).le)
  · exact (Leafwise.size_mul hx (rU r) (rV s) (jets_size (hU₁ r (by omega)))
      (jets_size (hV₁ s hs (by omega)))).trans ((weight_two (by omega)).2 (by omega) (by omega))

/-- The tensor product is bounded by the products of the jets. -/
theorem tensor_row (p : ℝ≥0∞) (r : ℕ) {G : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m → ℝ≥0∞}
    (h : size (fun x : SpatialLeaf Λ m => x.measure) p (quadratic r U V) ≲ G) :
    (fun x : SpatialLeaf Λ m => x.jets p r (tensorField (U x) (V x))) ≲ G := by
  have h₁ : jetLength r (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => tensorField (U x) (V x)) ≲
      quadratic r U V := by
    refine .of_real (3 ^ r * (Fintype.card ι * Fintype.card ι') * 2 ^ r : ℕ) fun ⟨x,y⟩ => ?_
    rw [jetLength_eq,quadratic_eq,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (jet_tensor x.C (hU x) (hV x) r (x.map y))
  have h₂ := Leafwise.size_mono (μ := fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.measure)
    (quadratic_regular hU hV) h₁ p
  rw [size_jetLength] at h₂
  exact h₂.trans h

end Products

/-- `‖d^m A‖₃ ≤ U` -/
theorem A_top_three :
    (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.jets 3 m x.A) ≲ lowSize :=
  .of_le fun _ => (le_self_add.trans le_self_add).trans le_add_self

/-- `‖d^m(A ⊗ A)‖₂ ≤ C η (D_m + U)` -/
theorem connection_square (hm : 1 ≤ m) : (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m =>
    x.jets 2 m (tensorField x.A x.A)) ≲ smallSize := by
  have hA := fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.smooth_A
  exact tensor_row hA hA 2 m (quadratic_small hA hA hm A_small A_small (fun i hi => A_six hi.le)
    (fun i _ hi => A_three hi.le) A_top_three A_top_three)

/-- `X ≤ C (Z + η (D_m + U))` -/
theorem connection_row (hm : 1 ≤ m) : (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m =>
    x.jets 2 (m + 1) x.A) ≲ fun x => x.jets 2 (m + 2) x.B' + x.smallSize := by
  let Φ : ((Fin 3 × Fin 4 × Fin 4) ⊕ (Fin 3 × Fin 3 × Fin 4 × Fin 4) → ℝ) →ₗ[ℝ]
      Fin 3 × Fin 4 × Fin 4 → ℝ :=
    LinearMap.funLeft ℝ ℝ Sum.inl + curlMap ∘ₗ LinearMap.funLeft ℝ ℝ Sum.inr
  have hE := fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.smooth_E₀
  have hB := fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.smooth_B'.grad (C := x.C)
  have hA (x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m) :
      x.A = fun p => Φ (joined x.E₀ (grad x.C x.B') p) :=
    funext fun p => funext fun a => (sub_add_cancel (x.A p a) (curl x.C x.B' p a)).symm
  refine .le_of (fun x => (congrArg (x.jets 2 (m + 1)) (hA x)).le)
    ((linear_row (fun x => (hE x).joined (hB x)) Φ 2 (m + 1)).trans
      (joined_row hE hB (by norm_num) ?_ ?_))
  · exact (Dominated.le_of (fun x => joined_left 2 (m + 1) x x.E₀ x.A₀)
      (pair_two hm m le_rfl)).trans (.of_le fun x => le_add_self)
  · exact .of_le fun x => (x.jets_grad 2 (m + 1) x.B').trans_le le_self_add

/-- `Y ≤ C (X + η (D_m + U))` -/
theorem curvature_row (hm : 1 ≤ m) : (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m =>
    x.jets 2 m x.R) ≲ fun x => x.jets 2 (m + 1) x.A + x.smallSize := by
  have hA := fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.smooth_A.grad (C := x.C)
  have hT := fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.smooth_A.tensor x.smooth_A
  have hR (x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m) : x.R = fun p =>
      (vacuumMap ∘ₗ cartanMap) (joined (grad x.C x.A) (tensorField x.A x.A) p) := by
    refine (vacuum_projection x.h.vacuum).trans ?_
    rw [spatial_projection]
    rfl
  refine .le_of (fun x => (congrArg (x.jets 2 m) (hR x)).le)
    ((linear_row (fun x => (hA x).joined (hT x)) (vacuumMap ∘ₗ cartanMap) 2 m).trans
      (joined_row hA hT (by norm_num) ?_ ?_))
  · exact .of_le fun x => (x.jets_grad 2 m x.A).trans_le le_self_add
  · exact (connection_square hm).trans (.of_le fun x => le_add_self)

/-- `η (D_m + U) ≤ δ (X + Y + Z) + C_δ D_m` -/
theorem small_absorbed {δ : ℝ} (hδ : 0 < δ) : ∃ c : ℝ, ∀ x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m,
    x.smallSize ≤ ENNReal.ofReal δ * (x.jets 2 (m + 1) x.A + x.jets 2 m x.R +
      x.jets 2 (m + 2) x.B') + ENNReal.ofReal c * x.dataSize := by
  obtain ⟨c,hc⟩ := (spatial_norms.{u₁,u₂,u₃,u₄} Λ m).2 δ hδ
  refine ⟨max c 0 + 1,fun x => ?_⟩
  rw [ENNReal.ofReal_add (le_max_right _ _) zero_le_one,ENNReal.ofReal_one,add_mul,one_mul,
    ← add_assoc,smallSize,lowSize,mul_add,add_comm]
  refine add_le_add ((hc x.toSpatialModel x.s).trans (add_le_add le_rfl ?_)) (x.small_mul _)
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_left _ _)) _

/-- `X + Y ≤ C (Z + D_m)` -/
theorem spatial_row (hm : 1 ≤ m) : (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m =>
    x.jets 2 (m + 1) x.A + x.jets 2 m x.R) ≲ fun x => x.jets 2 (m + 2) x.B' + x.dataSize := by
  have hX := connection_row.{u₁,u₂,u₃,u₄} (Λ := Λ) hm
  have hY : (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.jets 2 m x.R) ≲
      fun x => x.jets 2 (m + 2) x.B' + x.smallSize :=
    (curvature_row hm).trans (hX.add (.of_le fun x => le_add_self))
  obtain ⟨c,h₁,hc⟩ := (hX.add hY).bound
  have hc₀ : 0 < c := one_pos.trans_le h₁
  obtain ⟨c',hc'⟩ := small_absorbed.{u₁,u₂,u₃,u₄} (Λ := Λ) (m := m)
    (δ := (2 * c)⁻¹) (by positivity)
  let F (x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m) : ℝ≥0∞ :=
    ENNReal.ofReal c * (x.jets 2 (m + 2) x.B' + ENNReal.ofReal c' * x.dataSize) +
      2⁻¹ * x.jets 2 (m + 2) x.B'
  have hF : F ≲ fun x => x.jets 2 (m + 2) x.B' + x.dataSize := by
    refine .add (.scale c (.add (.of_le fun x => le_self_add)
      (.scale c' (.of_le fun x => le_add_self)))) ?_
    exact .of_le fun x => (mul_le_of_le_one_left zero_le (by simp)).trans le_self_add
  refine .le_of (g := fun x => ENNReal.ofReal 2 * F x) (fun x => ?_) (hF.scale 2)
  obtain ⟨hR,hA,-⟩ := x.summands m
  have hf := x.datum.finite.1
  have hv : x.jets 2 (m + 1) x.A + x.jets 2 m x.R ≠ ⊤ :=
    (ENNReal.add_lt_top.mpr ⟨hA.trans_lt hf,hR.trans_lt hf⟩).ne
  generalize hw : x.jets 2 (m + 1) x.A + x.jets 2 m x.R = v at hv ⊢
  have h := (hc x).trans (mul_le_mul_right (add_le_add le_rfl (hc' x)) _)
  rw [hw] at h
  have hd : ENNReal.ofReal c * ENNReal.ofReal (2 * c)⁻¹ = 2⁻¹ := by
    rw [← ENNReal.ofReal_mul hc₀.le,show c * (2 * c)⁻¹ = 2⁻¹ by field_simp,
      ENNReal.ofReal_inv_of_pos two_pos,ENNReal.ofReal_ofNat]
  have he : ENNReal.ofReal c * (x.jets 2 (m + 2) x.B' + (ENNReal.ofReal (2 * c)⁻¹ *
      (v + x.jets 2 (m + 2) x.B') + ENNReal.ofReal c' * x.dataSize)) = F x + 2⁻¹ * v := by
    calc _ = ENNReal.ofReal c * (x.jets 2 (m + 2) x.B' + ENNReal.ofReal c' * x.dataSize) +
          (ENNReal.ofReal c * ENNReal.ofReal (2 * c)⁻¹) * (v + x.jets 2 (m + 2) x.B') := by ring
      _ = _ := by rw [hd]; ring
  replace h := h.trans_eq he
  have hs : 2⁻¹ * v + 2⁻¹ * v = v := by
    rw [← add_mul,ENNReal.inv_two_add_inv_two,one_mul]
  have h₂ : 2⁻¹ * v ≤ F x :=
    ENNReal.le_of_add_le_add_right (ENNReal.mul_ne_top (by simp) hv) (hs.trans_le h)
  rw [ENNReal.ofReal_ofNat,two_mul,← hs]
  exact add_le_add h₂ h₂

/-- `η (D_m + U) ≤ C (Z + D_m)` -/
theorem small_row (hm : 1 ≤ m) : (smallSize : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m → ℝ≥0∞) ≲
    fun x => x.jets 2 (m + 2) x.B' + x.dataSize := by
  obtain ⟨c,hc⟩ := small_absorbed.{u₁,u₂,u₃,u₄} (Λ := Λ) (m := m) one_pos
  exact .le_of hc (.add (.scale 1 ((spatial_row hm).add (.of_le fun x => le_self_add)))
    (.scale c (.of_le fun x => le_add_self)))

end SpatialLeaf

open SpatialLeaf in
/-- **Lemma** `st:fd175-1:spatial-cartan`. `X + Y + ‖d^(m+1)A₀‖₂ ≤ C (Z + D_m)` on every leaf, with
one constant for all data with the fixed parameters. -/
theorem spatial_cartan (Λ : SpatialConstants) (m : ℕ) : ∃ c : ℝ, 1 ≤ c ∧
    ∀ (D : SpatialModel.{u₁,u₂,u₃,u₄} Λ m) (s : D.K.interval),
      D.h.topX D.K m s + D.h.topY D.K m s +
          (D.h.over D.K).slice 2 (jet D.C (m + 1) (temporalField D.C)) s ≤
        ENNReal.ofReal c * (D.h.topZ D.K D.B m s + D.h.sizeD D.K D.η m) := by
  by_cases hm : 1 ≤ m
  · have h : (fun x : SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m => x.jets 2 (m + 1) x.A₀) ≲
        fun x => x.jets 2 (m + 2) x.B' + x.dataSize :=
      (Dominated.le_of (fun x => joined_right 2 (m + 1) x x.E₀ x.A₀)
        (pair_two hm m le_rfl)).trans (small_row hm)
    obtain ⟨c,h₁,hc⟩ := ((spatial_row.{u₁,u₂,u₃,u₄} hm).add h).bound
    exact ⟨c,h₁,fun D s => hc ⟨D,s⟩⟩
  · exact ⟨1,le_rfl,fun D _ => (hm D.datum.order).elim⟩

end Curvature.Recovery
