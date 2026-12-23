import Curvature.Optical.FixedFace.Projections.Norm
import Curvature.Recovery.Order.EllipticCommutator
import Curvature.Recovery.Order.SpatialCalculus

/-!
# Arrays on families of leaves

For `st:fd176-1:energy` and `st:fd176-1:upgrade`. Some hypotheses of the temporal estimates hold
only on a part of the leaves, for example the bounds of the lapse or the finiteness of a norm. The
calculus of norms is therefore stated for a family `u` of leaves with an arbitrary index. An array
`U` on the family has the lengths `U.point j = |d^jU|` at all points and the norms
`U.row p j = ‖d^jU‖_p` on all leaves. The order `j` of a product is distributed to its factors, and
each distribution can use its own pair of exponents.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Topology Curvature.Optical.FixedFace
noncomputable section

universe u₁ u₂ u₃ u₄

namespace Curvature.Recovery

open DivCurl (arrayNorm arrayNorm_nonneg)
open Leafwise (Regular size)
open Optical.FixedFace (Dominated Projection.arrayNorm_sum)

variable {Λ : SpatialConstants} {m : ℕ} {ι : Type*}

/-- A smooth array on the slabs of the leaves of a family `u`. -/
structure FamilyArray (u : ι → SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m) (κ : Type*) where
  val : ∀ i, (u i).M → κ → ℝ
  smooth : ∀ i, SmoothArray (u i).I (val i)

namespace FamilyArray

variable {u : ι → SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m} {κ κ' κ'' : Type*}

/-! ### Operations -/

/-- The products of the entries of two arrays. -/
def tensor (U : FamilyArray u κ) (V : FamilyArray u κ') : FamilyArray u (κ × κ') :=
  ⟨fun i => tensorField (U.val i) (V.val i),fun i => (U.smooth i).tensor (V.smooth i)⟩

/-- The union of the entries of two arrays. -/
def join (U : FamilyArray u κ) (V : FamilyArray u κ') : FamilyArray u (κ ⊕ κ') :=
  ⟨fun i => joined (U.val i) (V.val i),fun i => (U.smooth i).joined (V.smooth i)⟩

/-- A fixed linear image of an array. -/
def image [Fintype κ] (Φ : (κ → ℝ) →ₗ[ℝ] κ' → ℝ) (U : FamilyArray u κ) : FamilyArray u κ' :=
  ⟨fun i q => Φ (U.val i q),fun i => linear_smooth Φ (U.smooth i)⟩

/-- The sum of finitely many arrays. -/
def total {K : Type*} [Fintype K] (U : K → FamilyArray u κ) : FamilyArray u κ :=
  ⟨fun i q b => ∑ k, (U k).val i q b,fun i b => SmoothScalar.sum _ fun k => (U k).smooth i b⟩

/-- The spatial gradient. -/
def grad (U : FamilyArray u κ) : FamilyArray u (Fin 3 × κ) :=
  ⟨fun i => Recovery.grad (u i).C (U.val i),fun i => (U.smooth i).grad⟩

/-- The array of all ordered derivatives of the order `j`. -/
def jets (U : FamilyArray u κ) (j : ℕ) : FamilyArray u ((Fin j → Fin 3) × κ) :=
  ⟨fun i => jet (u i).C j (U.val i),fun i => (U.smooth i).jet j⟩

/-- The leaf Laplacian of all entries. -/
def lap (U : FamilyArray u κ) : FamilyArray u κ :=
  ⟨fun i => lapField (u i).C (U.val i),fun i => (U.smooth i).lapField⟩

/-! ### Lengths and norms -/

variable [Fintype κ] [Fintype κ'] [Fintype κ''] {U : FamilyArray u κ} {V : FamilyArray u κ'}
  {W : FamilyArray u κ''} {F F' G : ι → ℝ≥0∞} {p q r : ℝ≥0∞} {j k : ℕ}

/-- `|d^jU|` at the points of the leaves -/
def point (U : FamilyArray u κ) (j : ℕ) (z : Σ i, (u i).leaf) : ℝ≥0∞ :=
  ‖arrayNorm (jet (u z.1).C j (U.val z.1) ((u z.1).map z.2))‖ₑ

/-- `‖d^jU‖_p` on the leaves -/
def row (U : FamilyArray u κ) (p : ℝ≥0∞) (j : ℕ) (i : ι) : ℝ≥0∞ := (u i).jets p j (U.val i)

theorem point_eq (U : FamilyArray u κ) (j : ℕ) (i : ι) (y : (u i).leaf) :
    U.point j ⟨i,y⟩ = ENNReal.ofReal (arrayNorm (jet (u i).C j (U.val i) ((u i).map y))) :=
  Real.enorm_of_nonneg (arrayNorm_nonneg _)

theorem point_regular (U : FamilyArray u κ) (j : ℕ) : Regular (U.point j) := fun i => by
  have h : Measurable fun y : (u i).leaf => arrayNorm (jet (u i).C j (U.val i) ((u i).map y)) :=
    level_measurable (u i).level.smooth.continuous ((U.smooth i).jet j)
  exact h.enorm

/-- The norms on the leaves are the sizes of the lengths. -/
theorem size_point (U : FamilyArray u κ) (p : ℝ≥0∞) (j : ℕ) :
    size (fun i => (u i).measure) p (U.point j) = U.row p j :=
  funext fun i => eLpNorm_enorm fun y => arrayNorm (jet (u i).C j (U.val i) ((u i).map y))

/-- A uniform bound of the lengths gives a uniform bound of all norms. -/
theorem row_of_point (h : U.point j ≲ V.point k) (p : ℝ≥0∞) : U.row p j ≲ V.row p k := by
  rw [← U.size_point,← V.size_point]
  exact Leafwise.size_mono (V.point_regular k) h p

theorem point_le (c : ℝ) (h : ∀ i q, arrayNorm (jet (u i).C j (U.val i) q) ≤
    c * arrayNorm (jet (u i).C k (V.val i) q)) : U.point j ≲ V.point k :=
  .of_real (max c 0) fun z => by
    obtain ⟨i,y⟩ := z
    rw [point_eq,point_eq,← ENNReal.ofReal_mul (le_max_right _ _)]
    exact ENNReal.ofReal_le_ofReal ((h i _).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (arrayNorm_nonneg _)))

theorem row_zero (U : FamilyArray u κ) (p : ℝ≥0∞) (i : ι) :
    U.row p 0 i = (u i).norm p (U.val i) := (u i).jets_zero p _

theorem grad_row (U : FamilyArray u κ) (p : ℝ≥0∞) (j : ℕ) : U.grad.row p j = U.row p (j + 1) :=
  funext fun i => (u i).jets_grad p j (U.val i)

theorem jets_row (U : FamilyArray u κ) (p : ℝ≥0∞) (j k : ℕ) :
    (U.jets j).row p k = U.row p (k + j) := funext fun i => (u i).jets_jet p j (U.val i) k

theorem image_point (Φ : (κ → ℝ) →ₗ[ℝ] κ' → ℝ) (U : FamilyArray u κ) (j : ℕ) :
    (U.image Φ).point j ≲ U.point j :=
  point_le (linearBound Φ) fun i q => words_linear_le (u i).C _ Φ (U.smooth i) q

/-- Fixed linear images. -/
theorem image_row (Φ : (κ → ℝ) →ₗ[ℝ] κ' → ℝ) (U : FamilyArray u κ) (p : ℝ≥0∞) (j : ℕ) :
    (U.image Φ).row p j ≲ U.row p j := row_of_point (image_point Φ U j) p

theorem join_point (U : FamilyArray u κ) (V : FamilyArray u κ') (j : ℕ) (z : Σ i, (u i).leaf) :
    (U.join V).point j z ≤ U.point j z + V.point j z := by
  obtain ⟨i,y⟩ := z
  rw [point_eq,point_eq,point_eq,← ENNReal.ofReal_add (arrayNorm_nonneg _) (arrayNorm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (words_joined (u i).C _ (U.val i) (V.val i) _).1

theorem join_row (hp : 1 ≤ p) (h₁ : U.row p j ≲ G) (h₂ : V.row p j ≲ G) :
    (U.join V).row p j ≲ G := by
  rw [← size_point] at h₁ h₂ ⊢
  exact .le_of (Leafwise.size_le (join_point U V j) p)
    (Leafwise.size_add hp (U.point_regular j) (V.point_regular j) h₁ h₂)

theorem total_point {K : Type*} [Fintype K] (U : K → FamilyArray u κ) (j : ℕ)
    (z : Σ i, (u i).leaf) : (total U).point j z ≤ ∑ k, (U k).point j z := by
  obtain ⟨i,y⟩ := z
  simp only [point_eq]
  rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => arrayNorm_nonneg _]
  refine ENNReal.ofReal_le_ofReal ((congrArg arrayNorm (funext fun a => ?_)).trans_le
    (Projection.arrayNorm_sum fun k => jet (u i).C j ((U k).val i) ((u i).map y)))
  exact (jet_apply (u i).C j _ a.1 a.2).trans ((dW_sum (u i).C (List.ofFn a.1) Finset.univ
    (fun k => (U k).smooth i a.2) _).trans (Finset.sum_congr rfl fun k _ =>
      (jet_apply (u i).C j _ a.1 a.2).symm))

theorem total_row {K : Type*} [Fintype K] (hp : 1 ≤ p) {U : K → FamilyArray u κ}
    (h : ∀ k, (U k).row p j ≲ G) : (total U).row p j ≲ G := by
  rw [← size_point]
  refine .le_of (Leafwise.size_le (total_point U j) p)
    (Leafwise.size_sum hp _ (fun k _ => (U k).point_regular j) fun k _ => ?_)
  rw [size_point]
  exact h k

/-- The exponent three between two and six. -/
theorem three_row (h₂ : U.row 2 j ≲ G) (h₆ : U.row 6 j ≲ G) : U.row 3 j ≲ G := by
  rw [← size_point] at h₂ h₆ ⊢
  exact Leafwise.size_three (U.point_regular j) h₂ h₆

/-! ### Products -/

/-- Bounds of `d^aU` in `L^p` and of `d^bV` in `L^q` with `1/p+1/q = 1/r`, whose product is bounded
by `G`. -/
def Pairing (U : FamilyArray u κ) (V : FamilyArray u κ') (r : ℝ≥0∞) (a b : ℕ) (G : ι → ℝ≥0∞) :
    Prop :=
  ∃ p q : ℝ≥0∞, p⁻¹ + q⁻¹ = r⁻¹ ∧ ∃ F F' : ι → ℝ≥0∞,
    U.row p a ≲ F ∧ V.row q b ≲ F' ∧ (fun i => F i * F' i) ≲ G

theorem Pairing.size {a b : ℕ} (h : Pairing U V r a b G) :
    size (fun i => (u i).measure) r (fun z => U.point a z * V.point b z) ≲ G := by
  obtain ⟨p,q,hr,F,F',h₁,h₂,h₃⟩ := h
  rw [← size_point] at h₁ h₂
  exact (Leafwise.size_mul hr (U.point_regular a) (V.point_regular b) h₁ h₂).trans h₃

/-- `∑ |d^aU| |d^bV|` over `a+b = j` -/
def pairs (U : FamilyArray u κ) (V : FamilyArray u κ') (j : ℕ) (z : Σ i, (u i).leaf) : ℝ≥0∞ :=
  ∑ e ∈ Finset.antidiagonal j, U.point e.1 z * V.point e.2 z

theorem pairs_eq (U : FamilyArray u κ) (V : FamilyArray u κ') (j : ℕ) (i : ι) (y : (u i).leaf) :
    pairs U V j ⟨i,y⟩ = ENNReal.ofReal (leibniz (u i).C j (U.val i) (V.val i) ((u i).map y)) := by
  rw [leibniz,ENNReal.ofReal_sum_of_nonneg fun e _ => jetPair_nonneg (u i).C _ _ _ e]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [point_eq,point_eq,jetPair,ENNReal.ofReal_mul (arrayNorm_nonneg _)]

theorem pairs_regular (U : FamilyArray u κ) (V : FamilyArray u κ') (j : ℕ) :
    Regular (pairs U V j) :=
  .sum _ fun e _ => (U.point_regular e.1).mul (V.point_regular e.2)

theorem pairs_size (hr : 1 ≤ r) (h : ∀ a b, a + b = j → Pairing U V r a b G) :
    size (fun i => (u i).measure) r (pairs U V j) ≲ G :=
  Leafwise.size_sum hr _ (fun e _ => (U.point_regular e.1).mul (V.point_regular e.2))
    fun e he => (h e.1 e.2 (Finset.mem_antidiagonal.mp he)).size

/-- The derivatives of a product are bounded by the products of the derivatives. -/
theorem tensor_point (U : FamilyArray u κ) (V : FamilyArray u κ') (j : ℕ) :
    (U.tensor V).point j ≲ pairs U V j := .of_real
      ((3 ^ j * (Fintype.card κ * Fintype.card κ') * 2 ^ j : ℕ) : ℝ) fun z => by
  obtain ⟨i,y⟩ := z
  rw [point_eq,pairs_eq,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (jet_tensor (u i).C (U.smooth i) (V.smooth i) j _)

/-- The rule for products with the order `j`. -/
theorem tensor_row (hr : 1 ≤ r) (h : ∀ a b, a + b = j → Pairing U V r a b G) :
    (U.tensor V).row r j ≲ G := by
  rw [← size_point]
  exact (Leafwise.size_mono (pairs_regular U V j) (tensor_point U V j) r).trans (pairs_size hr h)

/-- Three bounds with `1/p+1/q+1/s = 1/r` whose product is bounded by `G`. -/
def Triple (U : FamilyArray u κ) (V : FamilyArray u κ') (W : FamilyArray u κ'') (r : ℝ≥0∞)
    (a b c : ℕ) (G : ι → ℝ≥0∞) : Prop :=
  ∃ p q s : ℝ≥0∞, p⁻¹ + q⁻¹ + s⁻¹ = r⁻¹ ∧ ∃ F F' F'' : ι → ℝ≥0∞,
    U.row p a ≲ F ∧ V.row q b ≲ F' ∧ W.row s c ≲ F'' ∧ (fun i => F i * F' i * F'' i) ≲ G

theorem Triple.size {a b c : ℕ} (h : Triple U V W r a b c G) :
    size (fun i => (u i).measure) r (fun z => U.point a z * V.point b z * W.point c z) ≲ G := by
  obtain ⟨p,q,s,hr,F,F',F'',h₁,h₂,h₃,h₄⟩ := h
  rw [← size_point] at h₁ h₂ h₃
  exact (Leafwise.size_mul_three hr (U.point_regular a) (V.point_regular b) (W.point_regular c)
    h₁ h₂ h₃).trans h₄

/-- `∑ |d^aU| |d^bV| |d^cW|` over `a+b+c = j` -/
def triples (U : FamilyArray u κ) (V : FamilyArray u κ') (W : FamilyArray u κ'') (j : ℕ)
    (z : Σ i, (u i).leaf) : ℝ≥0∞ :=
  ∑ e ∈ Finset.antidiagonal j, ∑ e' ∈ Finset.antidiagonal e.2,
    U.point e.1 z * V.point e'.1 z * W.point e'.2 z

theorem triples_eq (U : FamilyArray u κ) (V : FamilyArray u κ') (W : FamilyArray u κ'') (j : ℕ)
    (i : ι) (y : (u i).leaf) : triples U V W j ⟨i,y⟩ =
      ENNReal.ofReal (cubic (u i).C j (U.val i) (V.val i) (W.val i) ((u i).map y)) := by
  have hn (e e' : ℕ × ℕ) : 0 ≤ arrayNorm (jet (u i).C e.1 (U.val i) ((u i).map y)) *
      arrayNorm (jet (u i).C e'.1 (V.val i) ((u i).map y)) :=
    mul_nonneg (arrayNorm_nonneg _) (arrayNorm_nonneg _)
  rw [cubic,ENNReal.ofReal_sum_of_nonneg fun e _ => Finset.sum_nonneg fun e' _ =>
    mul_nonneg (hn e e') (arrayNorm_nonneg _)]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun e' _ => mul_nonneg (hn e e') (arrayNorm_nonneg _)]
  refine Finset.sum_congr rfl fun e' _ => ?_
  rw [point_eq,point_eq,point_eq,ENNReal.ofReal_mul (hn e e'),
    ENNReal.ofReal_mul (arrayNorm_nonneg _)]

theorem triples_regular (U : FamilyArray u κ) (V : FamilyArray u κ') (W : FamilyArray u κ'')
    (j : ℕ) : Regular (triples U V W j) := .sum _ fun e _ => .sum _ fun e' _ =>
  ((U.point_regular e.1).mul (V.point_regular e'.1)).mul (W.point_regular e'.2)

theorem triples_size (hr : 1 ≤ r) (h : ∀ a b c, a + b + c = j → Triple U V W r a b c G) :
    size (fun i => (u i).measure) r (triples U V W j) ≲ G := by
  have hm (e e' : ℕ × ℕ) :=
    ((U.point_regular e.1).mul (V.point_regular e'.1)).mul (W.point_regular e'.2)
  refine Leafwise.size_sum hr _ (fun e _ => .sum _ fun e' _ => hm e e') fun e he =>
    Leafwise.size_sum hr _ (fun e' _ => hm e e') fun e' he' => (h e.1 e'.1 e'.2 ?_).size
  have h₁ := Finset.mem_antidiagonal.mp he
  have h₂ := Finset.mem_antidiagonal.mp he'
  omega

/-! ### The Laplacian of the derivatives -/

/-- The connection of the leaves. -/
def connection (u : ι → SpatialLeaf.{u₁,u₂,u₃,u₄} Λ m) : FamilyArray u (Fin 3 × Fin 4 × Fin 4) :=
  ⟨fun i => (u i).A,fun i => (u i).smooth_A⟩

/-- `Δd^jU` is bounded by `d^jΔU` and the products `A dU` and `A A U` of the word commutator. -/
theorem lap_point (U : FamilyArray u κ) (j : ℕ) : (U.jets j).lap.point 0 ≲ fun z =>
    U.lap.point j z + (pairs (connection u) U.grad j z +
      triples (connection u) (connection u) U j z) := by
  obtain ⟨c,hc,h⟩ := laplacian_jet.{u₁,u₂,u₃,0,u₄} κ j
  refine .of_real c fun z => ?_
  obtain ⟨i,y⟩ := z
  rw [point_eq,point_eq,pairs_eq,triples_eq,← ENNReal.ofReal_add (leibniz_nonneg _ _ _ _ _)
    (cubic_nonneg _ _ _ _ _ _),← ENNReal.ofReal_add (arrayNorm_nonneg _)
    (add_nonneg (leibniz_nonneg _ _ _ _ _) (cubic_nonneg _ _ _ _ _ _)),← ENNReal.ofReal_mul hc]
  refine ENNReal.ofReal_le_ofReal ((jet_zero (u i).C _).trans_le ?_)
  exact h (u i).C (u i).level (U.smooth i) y

/-- The norms of `Δd^jU`. -/
theorem lap_row (hr : 1 ≤ r) (h₁ : U.lap.row r j ≲ G)
    (h₂ : ∀ a b, a + b = j → Pairing (connection u) U.grad r a b G)
    (h₃ : ∀ a b c, a + b + c = j → Triple (connection u) (connection u) U r a b c G) :
    (U.jets j).lap.row r 0 ≲ G := by
  have hp := pairs_regular (connection u) U.grad j
  have ht := triples_regular (connection u) (connection u) U j
  rw [← size_point] at h₁ ⊢
  exact (Leafwise.size_mono ((U.lap.point_regular j).add (hp.add ht)) (lap_point U j) r).trans
    (Leafwise.size_add hr (U.lap.point_regular j) (hp.add ht) h₁
      (Leafwise.size_add hr hp ht (pairs_size hr h₂) (triples_size hr h₃)))

/-! ### Inequalities on the leaves -/

/-- (S) from `L²` to `L⁶`. -/
theorem sobolev_row (U : FamilyArray u κ) (h₀ : ∀ i, ∃ r : ℝ≥0∞, 1 ≤ r ∧ r < ⊤ ∧ U.row r j i < ⊤)
    (h₁ : ∀ i, U.row 2 (j + 1) i < ⊤) : U.row 6 j ≲ U.row 2 (j + 1) := by
  refine .le_of (fun i => ?_) ((Dominated.scale Λ.scalar (.refl _)).natCast_mul
    (Fintype.card ((Fin j → Fin 3) × κ)))
  have h := level_sobolev (u i).C (u i).level ((U.smooth i).jet j) (u i).inputs.sobolev
    (.inl ⟨rfl,rfl⟩) (h₀ i) (((u i).grad_jets 2 j (U.val i)).trans_lt (h₁ i))
  exact h.trans_eq (congrArg (fun n => (Fintype.card ((Fin j → Fin 3) × κ) : ℝ≥0∞) *
    (ENNReal.ofReal Λ.scalar * n)) ((u i).grad_jets 2 j (U.val i)))

/-- (E3) for the array `d^jU`. -/
theorem second_row (U : FamilyArray u κ) (h₀ : ∀ i, U.row 6 j i < ⊤)
    (h₁ : ∀ i, U.row 2 (j + 1) i < ⊤) (h₂ : ∀ i, (U.jets j).lap.row 2 0 i < ⊤) :
    U.row 2 (j + 2) ≲ fun i => (U.jets j).lap.row 2 0 i + U.row 2 (j + 1) i := by
  refine .le_of (fun i => ?_) (((Dominated.refl _).scale Λ.scalar).natCast_mul
    (Fintype.card ((Fin j → Fin 3) × κ)))
  have hz := (U.jets j).lap.row_zero 2 i
  have h := level_second (u i).C (u i).level ((U.smooth i).jet j) (by norm_num)
    (u i).inputs.second_two (h₀ i) (((u i).grad_jets 2 j (U.val i)).trans_lt (h₁ i))
    (hz.symm.trans_lt (h₂ i))
  refine (((u i).jets_jet 2 j (U.val i) 2).trans
    (congrArg ((u i).jets 2 · (U.val i)) (add_comm 2 j))).symm.trans_le (h.trans_eq ?_)
  exact congrArg₂ (fun a b => (Fintype.card ((Fin j → Fin 3) × κ) : ℝ≥0∞) *
    (ENNReal.ofReal Λ.scalar * (a + b))) hz.symm ((u i).grad_jets 2 j (U.val i))

end FamilyArray

end Curvature.Recovery
