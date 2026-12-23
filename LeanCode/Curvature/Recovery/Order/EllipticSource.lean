import Curvature.Recovery.Order.JetProducts
import Curvature.Recovery.Order.LeafArrays
import Curvature.Recovery.Order.SpatialSource
import Curvature.Recovery.Order.TemporalLists

/-!
# The joint source of the remainder and the temporal connection

For `st:fd175-1:remainder-elliptic`. With `P = (E₀,A₀)` and the lists `L = (A,dB,a)`,
`H = (A,dB,A₀)` and `Z = (𝐑,dA,d²B,dA₀)` the two source equations give `ΔP ∈ L Z + L H²` on every
leaf. The contractions are one linear map, chosen before all data.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology
noncomputable section

universe u₁ u₂ u₃ u₄ u₅

namespace Curvature.Recovery.Elliptic

open Connection (Level Mat Setting)

/-- The values at a point that occur in the two sources. -/
structure Values where
  /-- the spatial connection -/
  A : Fin 3 × Fin 4 × Fin 4 → ℝ
  /-- the gradient of the potential -/
  dB : Fin 3 × Fin 3 × Fin 4 × Fin 4 → ℝ
  /-- the acceleration -/
  a : Fin 3 → ℝ
  /-- the temporal connection -/
  A₀ : Unit × Fin 4 × Fin 4 → ℝ
  /-- the curvature -/
  R : (Fin 4 × Fin 4) × Fin 4 × Fin 4 → ℝ
  /-- the gradient of the spatial connection -/
  dA : Fin 3 × Fin 3 × Fin 4 × Fin 4 → ℝ
  /-- the second derivatives of the potential -/
  ddB : (Fin 2 → Fin 3) × Fin 3 × Fin 4 × Fin 4 → ℝ
  /-- the gradient of the temporal connection -/
  dA₀ : Fin 3 × Unit × Fin 4 × Fin 4 → ℝ

namespace Values

/-- The values in the spatial source. -/
def spatial (v : Values) : SpatialSource.Values := ⟨v.A,v.R,v.dA,v.dB,v.ddB⟩

/-- The complete connection. -/
def connection (v : Values) (b : Fin 4 × Fin 4 × Fin 4) : ℝ :=
  Fin.cases (v.A₀ ((),b.2)) (fun i => v.A (i,b.2)) b.1

/-- The products in the temporal source. -/
def temporalProducts := joined (tensorField (joined A a) (joined R (joined dA dA₀)))
  (tensorField (joined A a) (tensorField connection connection))

/-- `L = (A,dB,a)` -/
def L := joined A (joined dB a)
/-- `H = (A,dB,A₀)` -/
def H := joined A (joined dB A₀)
/-- `Z = (𝐑,dA,d²B,dA₀)` -/
def Z := joined R (joined dA (joined ddB dA₀))
/-- `L ⊗ Z` and `L ⊗ H ⊗ H` -/
def products := joined (tensorField L Z) (tensorField L (tensorField H H))

section Lists

variable {T κ κ' o : Type*}

theorem left_le (U : T → κ → ℝ) (V : T → κ' → ℝ) : coordinates U ≤ coordinates (joined U V) :=
  le_sup_left.trans (coordinates_sup U V)

theorem right_le (U : T → κ → ℝ) (V : T → κ' → ℝ) : coordinates V ≤ coordinates (joined U V) :=
  le_sup_right.trans (coordinates_sup U V)

/-- The entries of a product of two arrays with entries in given classes. -/
theorem tensor_le {U : T → κ → ℝ} {V : T → κ' → ℝ} {S S' : Submodule ℝ (T → ℝ)}
    (h : coordinates U ≤ S) (h' : coordinates V ≤ S') : coordinates (tensorField U V) ≤ S * S' :=
  coordinates_le fun b => Submodule.mul_mem_mul (h (entry_mem U b.1)) (h' (entry_mem V b.2))

theorem joined_le {U : T → κ → ℝ} {V : T → κ' → ℝ} {S : Submodule ℝ (T → ℝ)}
    (h : coordinates U ≤ S) (h' : coordinates V ≤ S) : coordinates (joined U V) ≤ S :=
  coordinates_le fun b => match b with
    | .inl b => h (entry_mem U b)
    | .inr b => h' (entry_mem V b)

theorem linear_mem [Fintype κ] {U : T → κ → ℝ} {S : Submodule ℝ (T → ℝ)} (h : coordinates U ≤ S)
    (Φ : (κ → ℝ) →ₗ[ℝ] o → ℝ) (b : o) : (fun z => Φ (U z) b) ∈ S := by
  obtain ⟨c,hc⟩ := linear_entry Φ
  have he : (fun z => Φ (U z) b) = ∑ i, c b i • fun z => U z i := by
    funext z
    rw [hc,Finset.sum_apply]
    rfl
  rw [he]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (h (entry_mem U i))

end Lists

theorem A_L : coordinates A ≤ coordinates L := left_le _ _
theorem dB_L : coordinates dB ≤ coordinates L := (left_le _ _).trans (right_le _ _)
theorem a_L : coordinates a ≤ coordinates L := (right_le _ _).trans (right_le _ _)
theorem A_H : coordinates A ≤ coordinates H := left_le _ _
theorem dB_H : coordinates dB ≤ coordinates H := (left_le _ _).trans (right_le _ _)
theorem A₀_H : coordinates A₀ ≤ coordinates H := (right_le _ _).trans (right_le _ _)
theorem R_Z : coordinates R ≤ coordinates Z := left_le _ _
theorem dA_Z : coordinates dA ≤ coordinates Z := (left_le _ _).trans (right_le _ _)
theorem ddB_Z : coordinates ddB ≤ coordinates Z :=
  ((left_le _ _).trans (right_le _ _)).trans (right_le _ _)
theorem dA₀_Z : coordinates dA₀ ≤ coordinates Z :=
  ((right_le _ _).trans (right_le _ _)).trans (right_le _ _)

theorem connection_H : coordinates connection ≤ coordinates H := coordinates_le fun b => by
  obtain ⟨μ,b⟩ := b
  refine Fin.cases ?_ (fun i => ?_) μ
  · exact A₀_H (entry_mem A₀ ((),b))
  · exact A_H (entry_mem A (i,b))

theorem two_le : coordinates L * coordinates Z ≤ coordinates products :=
  (coordinates_mul L Z).trans (left_le _ _)

theorem three_le : coordinates L * (coordinates H * coordinates H) ≤ coordinates products :=
  ((mul_le_mul' le_rfl (coordinates_mul H H)).trans (coordinates_mul L _)).trans (right_le _ _)

theorem spatial_le : coordinates (fun v : Values => SpatialSource.sourceProducts v.spatial) ≤
    coordinates products := by
  have h₂ := two_le
  have h₃ := three_le
  have h₂' : coordinates Z * coordinates L ≤ coordinates products := (mul_comm _ _).trans_le h₂
  refine joined_le ((tensor_le R_Z dB_L).trans h₂') (joined_le ((tensor_le dA_Z dB_L).trans h₂')
    (joined_le ((tensor_le A_L ddB_Z).trans h₂) (joined_le ?_ ((tensor_le A_L dA_Z).trans h₂))))
  refine (tensor_le (tensor_le A_L A_H) dB_H).trans ?_
  rw [mul_assoc]
  exact h₃

theorem temporal_le : coordinates temporalProducts ≤ coordinates products :=
  joined_le ((tensor_le (joined_le A_L a_L) (joined_le R_Z (joined_le dA_Z dA₀_Z))).trans two_le)
    ((tensor_le (joined_le A_L a_L) (tensor_le connection_H connection_H)).trans three_le)

/-- Both sources are one fixed linear map of the products. -/
theorem exists_source (Φ : (_ → ℝ) →ₗ[ℝ] Fin 3 × Fin 4 × Fin 4 → ℝ)
    (Φ' : (_ → ℝ) →ₗ[ℝ] Unit × Fin 4 × Fin 4 → ℝ) :
    ∃ Ψ : (_ → ℝ) →ₗ[ℝ] (Fin 3 × Fin 4 × Fin 4) ⊕ (Unit × Fin 4 × Fin 4) → ℝ, ∀ v : Values,
      joined (fun v : Values => Φ (SpatialSource.sourceProducts v.spatial))
        (fun v => Φ' (temporalProducts v)) v = Ψ (products v) :=
  exists_linear fun b => match b with
    | .inl b => linear_mem spatial_le Φ b
    | .inr b => linear_mem temporal_le Φ' b

end Values

section Slab

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  (C : Setting I g t) (B : Fin 3 → M → Mat)

/-- `P = (E₀,A₀)` -/
def unknown := joined (curlError C B) (temporalField C)
/-- `L = (A,dB,a)` -/
def lowerList := joined (spatialField C) (joined (grad C (matrices B)) (accelerationField C))
/-- `H = (A,dB,A₀)` -/
def fieldList := joined (spatialField C) (joined (grad C (matrices B)) (temporalField C))
/-- `Z = (𝐑,dA,d²B,dA₀)` -/
def upperList := joined (curvatureField C) (joined (grad C (spatialField C))
  (joined (jet C 2 (matrices B)) (grad C (temporalField C))))
/-- `L ⊗ Z` and `L ⊗ H ⊗ H` -/
def productList := joined (tensorField (lowerList C B) (upperList C B))
  (tensorField (lowerList C B) (tensorField (fieldList C B) (fieldList C B)))

/-- The values of the fields at a point. -/
def valuesAt (p : M) : Values where
  A := spatialField C p
  dB := grad C (matrices B) p
  a := accelerationField C p
  A₀ := temporalField C p
  R := curvatureField C p
  dA := grad C (spatialField C) p
  ddB := jet C 2 (matrices B) p
  dA₀ := grad C (temporalField C) p

theorem products_valuesAt (p : M) : (valuesAt C B p).products = productList C B p := rfl

theorem temporal_valuesAt (p : M) : (valuesAt C B p).temporalProducts =
    TemporalSource.Values.products (TemporalSource.valuesAt C p) := by
  have hW : TemporalSource.Values.W (TemporalSource.valuesAt C p) =
      joined Values.A Values.a (valuesAt C B p) := by
    funext b
    cases b with
    | inl b => rfl
    | inr i => exact (C.temporal_boost i _).1
  have hA : (valuesAt C B p).connection = (TemporalSource.valuesAt C p).A := by
    funext ⟨μ,b⟩
    refine Fin.cases rfl (fun i => rfl) μ
  funext a
  cases a with
  | inl a => exact congrArg (· * _) (congrFun hW.symm a.1)
  | inr a =>
    exact congrArg₂ (· * ·) (congrFun hW.symm a.1)
      (congrArg₂ (· * ·) (congrFun hA a.2.1) (congrFun hA a.2.2))

variable {K N : Type*} [TopologicalSpace K] [TopologicalSpace N] [ChartedSpace K N]
  {J : ModelWithCorners ℝ Harmonic.X K} [IsManifold J ∞ N] {s : ℝ} {j : N → M}
  (L : Level I J t s j) {C B}

include L in
theorem spatial_valuesAt (hB : ∀ l u v, SmoothScalar I fun p => B l p u v) (x : N) :
    (valuesAt C B (j x)).spatial =
      SpatialSource.valuesAt C J j (fun l y => B l (j y)) x := by
  have h₁ : (valuesAt C B (j x)).dB =
      (SpatialSource.valuesAt C J j (fun l y => B l (j y)) x).dB :=
    funext fun b => (C.leaf_directional L (hB b.2.1 b.2.2.1 b.2.2.2) b.1 x).symm
  have h₂ : (valuesAt C B (j x)).ddB =
      (SpatialSource.valuesAt C J j (fun l y => B l (j y)) x).ddB := by
    funext ⟨w,b⟩
    refine (jet_apply C 2 (j x) w b).trans ?_
    refine (Connection.Words.composite_restrict C L _ (hB b.1 b.2.1 b.2.2) x).symm.trans ?_
    rw [List.ofFn_succ,List.ofFn_succ,List.ofFn_zero]
    rfl
  rw [Values.spatial,h₁,h₂]
  rfl

end Slab

/-- The source of the remainder in the values on the slab, for every leaf on which the potential
solves its equation. -/
theorem spatial_class : ∃ Φ : (_ → ℝ) →ₗ[ℝ] Fin 3 × Fin 4 × Fin 4 → ℝ,
    ∀ {E : Type u₁} {H : Type u₂} {M : Type u₃} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
      {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
      (C : Setting I g t) {K : Type u₄} {N : Type u₅} [TopologicalSpace K] [TopologicalSpace N]
      [ChartedSpace K N] {J : ModelWithCorners ℝ Harmonic.X K} [IsManifold J ∞ N] {s : ℝ}
      {j : N → M} (_ : Level I J t s j) {B : Fin 3 → M → Mat},
      C.metric.Vacuum → C.Coulomb → (∀ l u v, SmoothScalar I fun p => B l p u v) →
      (∀ l u v x, C.lap (fun p => B l p u v) (j x) = -curlA C l (j x) u v) →
      ∀ x, lapField C (curlError C B) (j x) =
        Φ (SpatialSource.sourceProducts (valuesAt C B (j x)).spatial) := by
  obtain ⟨Φ,hΦ⟩ := SpatialSource.source_class.{u₁,u₂,u₃,u₄,u₅}
  refine ⟨Φ,fun C K N _ _ _ J _ s j L B hv hc hB he x => ?_⟩
  rw [spatial_valuesAt L hB x]
  refine .trans (funext fun a => ?_) (hΦ C L hv hc (fun l u v => (hB l u v).comp L.extension)
    (fun l u v y => ?_) x)
  · refine (C.lap_leaf L (curlError_smooth C hB a) x).trans
      (congrArg (fun f => C.laplacian L f x) (funext fun y => ?_))
    refine congrArg (C.A a.1.succ (j y) a.2.1 a.2.2 - ·) (Finset.sum_congr rfl fun p _ =>
      Finset.sum_congr rfl fun l _ => congrArg (WeylArray.epsilon a.1 p l * ·) ?_)
    exact (C.leaf_directional L (hB l a.2.1 a.2.2) p y).symm
  · exact neg_eq_iff_eq_neg.mpr ((C.lap_leaf L (hB l u v) y).symm.trans (he l u v y))

/-- The class `ΔP ∈ L Z + L H²` on every leaf on which the potential solves its equation. -/
theorem source_class : ∃ Ψ : (_ → ℝ) →ₗ[ℝ] (Fin 3 × Fin 4 × Fin 4) ⊕ (Unit × Fin 4 × Fin 4) → ℝ,
    ∀ {E : Type u₁} {H : Type u₂} {M : Type u₃} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
      {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
      (C : Setting I g t) {K : Type u₄} {N : Type u₅} [TopologicalSpace K] [TopologicalSpace N]
      [ChartedSpace K N] {J : ModelWithCorners ℝ Harmonic.X K} [IsManifold J ∞ N] {s : ℝ}
      {j : N → M} (_ : Level I J t s j) {B : Fin 3 → M → Mat},
      C.metric.Vacuum → C.Coulomb → (∀ l u v, SmoothScalar I fun p => B l p u v) →
      (∀ l u v x, C.lap (fun p => B l p u v) (j x) = -curlA C l (j x) u v) →
      ∀ x, lapField C (unknown C B) (j x) = Ψ (productList C B (j x)) := by
  obtain ⟨Φ,hΦ⟩ := spatial_class.{u₁,u₂,u₃,u₄,u₅}
  obtain ⟨Φ',hΦ'⟩ := TemporalSource.source_class.{u₁,u₂,u₃}
  obtain ⟨Ψ,hΨ⟩ := Values.exists_source Φ Φ'
  refine ⟨Ψ,fun C K N _ _ _ J _ s j L B hv hc hB he x => ?_⟩
  rw [← products_valuesAt,← hΨ]
  funext a
  cases a with
  | inl a => exact congrFun (hΦ C L hv hc hB he x) a
  | inr a =>
    refine .trans ?_ (congrArg (fun v => Φ' v a) (temporal_valuesAt C B (j x))).symm
    exact congrFun (hΦ' C hv hc (j x)) a

end Curvature.Recovery.Elliptic
