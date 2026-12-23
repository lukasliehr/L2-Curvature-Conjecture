import Curvature.Connection.Classes.TemporalBound
import Curvature.Connection.Equations.First
import Curvature.Recovery.Order.ProductLists
import Curvature.Recovery.Setting.Bounds

/-!
# The source of the temporal connection as a fixed list of products

The class assertion of `st:fd175-1:A0-source`. The signed lists of `st:connection:A0`(c) are chosen
before the slab. Each of their products has a factor in `W = (A,a)`. Cartan's equation replaces a
time derivative `TA` by `dA₀`, a curvature entry and quadratic terms in the connection. So `ΔA₀` is
the image of the array of the products `W (𝐑,dA,dA₀)` and `W 𝒜 𝒜` under one fixed linear map.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology
noncomputable section

universe u₁ u₂ u₃

namespace Curvature.Recovery.TemporalSource

open Connection (D Mat Setting SignedList comm matrix)
open Connection.FrameAlgebra (temporalFamily pot der)
open Connection.Family (conn)

/-- The values at one point of the full connection and of the arrays `𝐑`, `dA` and `dA₀`. -/
structure Values where
  A : Fin 4 × Fin 4 × Fin 4 → ℝ
  R : (Fin 4 × Fin 4) × Fin 4 × Fin 4 → ℝ
  dA : Fin 3 × Fin 3 × Fin 4 × Fin 4 → ℝ
  dA₀ : Fin 3 × Unit × Fin 4 × Fin 4 → ℝ

namespace Values

/-- The array `W = (A,a)`. -/
def W (v : Values) : (Fin 3 × Fin 4 × Fin 4) ⊕ Fin 3 → ℝ :=
  Sum.elim (fun b => v.A (b.1.succ,b.2)) fun i => v.A (0,0,i.succ)

/-- The array `(𝐑,dA,dA₀)`. -/
def Y : Values → ((Fin 4 × Fin 4) × Fin 4 × Fin 4) ⊕ (Fin 3 × Fin 3 × Fin 4 × Fin 4) ⊕
    (Fin 3 × Unit × Fin 4 × Fin 4) → ℝ := joined R (joined dA dA₀)

/-- The products `W (𝐑,dA,dA₀)` and `W 𝒜 𝒜`. -/
def products := joined (tensorField W Y) (tensorField W (tensorField A A))

/-- The time derivative of the spatial connection by Cartan's equation. -/
def TA (b : Fin 3 × Fin 4 × Fin 4) : Values → ℝ := (fun v => v.dA₀ (b.1,(),b.2)) +
  (fun v => v.R ((0,b.1.succ),b.2)) + (fun v => v.A (0,0,b.1.succ)) * (fun v => v.A (0,b.2)) +
    ∑ l : Fin 3, ((fun v => v.A (0,l.succ,b.1.succ)) - fun v => v.A (b.1.succ,0,l.succ)) *
      (fun v => v.A (l.succ,b.2)) -
    ∑ κ : Fin 4, ((fun v => v.A (0,b.2.1,κ)) * (fun v => v.A (b.1.succ,κ,b.2.2)) -
      (fun v => v.A (b.1.succ,b.2.1,κ)) * fun v => v.A (0,κ,b.2.2))

/-- The entries of `W`. -/
def potential : pot.Index → Values → ℝ
  | .inl b => fun v => v.A (b.1.succ,b.2)
  | .inr i => fun v => v.A (0,0,i.succ)

/-- The entries of `dA`, `TA` and `dA₀`. -/
def derivative : der.Index → Values → ℝ
  | .inl (.inl b) => fun v => v.dA b
  | .inl (.inr b) => TA b
  | .inr b => fun v => v.dA₀ (b.1,(),b.2)

/-- The entries of the full connection. -/
def connection : conn.Index → Values → ℝ
  | .inl b => fun v => v.A (b.1.succ,b.2)
  | .inr b => fun v => v.A (0,b)

/-- The products in the signed lists. -/
def generator : temporalFamily.Index → Values → ℝ
  | .inl b => potential b.1 * derivative b.2
  | .inr b => potential b.1.1 * potential b.1.2 * connection b.2

/-- The value of a signed list. -/
def signed (L : SignedList temporalFamily) : Values → ℝ :=
  (L.map fun x => ((x.1 : ℤ) : ℝ) • generator x.2).sum

/-! ### Membership -/

local notation "𝐖" => coordinates W
local notation "𝐘" => coordinates Y
local notation "𝐀" => coordinates A

theorem potential_mem (b : pot.Index) : potential b ∈ 𝐖 := by
  cases b with
  | inl b => exact entry_mem W (.inl b)
  | inr i => exact entry_mem W (.inr i)

theorem connection_mem (b : conn.Index) : connection b ∈ 𝐀 := by
  cases b with
  | inl b => exact entry_mem A (b.1.succ,b.2)
  | inr b => exact entry_mem A (0,b)

theorem potential_connection (b : pot.Index) : potential b ∈ 𝐀 := by
  cases b with
  | inl b => exact entry_mem A (b.1.succ,b.2)
  | inr i => exact entry_mem A (0,0,i.succ)

theorem TA_mem (b : Fin 3 × Fin 4 × Fin 4) : TA b ∈ 𝐘 ⊔ 𝐀 * 𝐀 := by
  have hA {f : Values → ℝ} (hf : f ∈ 𝐀 * 𝐀) : f ∈ 𝐘 ⊔ 𝐀 * 𝐀 := Submodule.mem_sup_right hf
  have hY {f : Values → ℝ} (hf : f ∈ 𝐘) : f ∈ 𝐘 ⊔ 𝐀 * 𝐀 := Submodule.mem_sup_left hf
  refine Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
    (hY (entry_mem Y (.inr (.inr (b.1,(),b.2))))) (hY (entry_mem Y (.inl ((0,b.1.succ),b.2)))))
    (hA (Submodule.mul_mem_mul (entry_mem A _) (entry_mem A _))))
    (Submodule.sum_mem _ fun l _ => hA (Submodule.mul_mem_mul
      (Submodule.sub_mem _ (entry_mem A _) (entry_mem A _)) (entry_mem A _))))
    (Submodule.sum_mem _ fun κ _ => hA (Submodule.sub_mem _
      (Submodule.mul_mem_mul (entry_mem A _) (entry_mem A _))
      (Submodule.mul_mem_mul (entry_mem A _) (entry_mem A _))))

theorem derivative_mem (b : der.Index) : derivative b ∈ 𝐘 ⊔ 𝐀 * 𝐀 := by
  rcases b with (b | b) | b
  · exact Submodule.mem_sup_left (entry_mem Y (.inr (.inl b)))
  · exact TA_mem b
  · exact Submodule.mem_sup_left (entry_mem Y (.inr (.inr (b.1,(),b.2))))

theorem generator_mem (b : temporalFamily.Index) : generator b ∈ 𝐖 * 𝐘 ⊔ 𝐖 * (𝐀 * 𝐀) := by
  rw [← Submodule.mul_sup]
  rcases b with b | b
  · exact Submodule.mul_mem_mul (potential_mem b.1) (derivative_mem b.2)
  · change potential b.1.1 * potential b.1.2 * connection b.2 ∈ _
    rw [mul_assoc]
    exact Submodule.mul_mem_mul (potential_mem b.1.1) (Submodule.mem_sup_right
      (Submodule.mul_mem_mul (potential_connection b.1.2) (connection_mem b.2)))

theorem signed_mem (L : SignedList temporalFamily) : signed L ∈ coordinates products := by
  have h : 𝐖 * 𝐘 ⊔ 𝐖 * (𝐀 * 𝐀) ≤ coordinates products :=
    (sup_le_sup (coordinates_mul W Y) ((mul_le_mul' le_rfl (coordinates_mul A A)).trans
      (coordinates_mul W (tensorField A A)))).trans (coordinates_sup _ _)
  refine list_sum_mem fun f hf => ?_
  obtain ⟨x,-,rfl⟩ := List.mem_map.mp hf
  exact Submodule.smul_mem _ _ (h (generator_mem x.2))

end Values

/-! ### Evaluation -/

section Evaluation

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  (C : Setting I g t)

/-- The arrays of the source at a point. -/
def valuesAt (p : M) : Values where
  A := connectionField C p
  R := curvatureField C p
  dA := grad C (spatialField C) p
  dA₀ := grad C (temporalField C) p

theorem potential_value (b : pot.Index) (p : M) :
    Values.potential b (valuesAt C p) = C.value pot b p := by
  cases b with
  | inl b => rfl
  | inr i => exact (C.temporal_boost i p).1.trans (C.ev_a p i).symm

theorem connection_value (b : conn.Index) (p : M) :
    Values.connection b (valuesAt C p) = C.value conn b p := by
  cases b <;> rfl

theorem TA_value (b : Fin 3 × Fin 4 × Fin 4) (p : M) :
    Values.TA b (valuesAt C p) = matrix C.T (C.A b.1.succ) p b.2.1 b.2.2 := by
  rw [C.TA]
  have hR (l : Fin 3) : C.R b.1 l p = C.A 0 p l.succ b.1.succ - C.A b.1.succ p 0 l.succ := by
    rw [(C.spatial_boost b.1 l p).1,sub_neg_eq_add,add_comm]
    rfl
  have hc : comm (C.A 0 p) (C.A b.1.succ p) b.2.1 b.2.2 = ∑ κ : Fin 4,
      (C.A 0 p b.2.1 κ * C.A b.1.succ p κ b.2.2 - C.A b.1.succ p b.2.1 κ * C.A 0 p κ b.2.2) := by
    change (C.A 0 p * C.A b.1.succ p - C.A b.1.succ p * C.A 0 p) _ _ = _
    rw [Matrix.sub_apply,Matrix.mul_apply,Matrix.mul_apply,Finset.sum_sub_distrib]
  rw [Matrix.sub_apply,Matrix.add_apply,Matrix.add_apply,Matrix.add_apply,Matrix.sum_apply,hc,
    ← (C.temporal_boost b.1 p).1]
  simp only [Values.TA,Pi.sub_apply,Pi.add_apply,Finset.sum_apply,Pi.mul_apply,Matrix.smul_apply,
    smul_eq_mul,hR]
  rfl

theorem derivative_value (b : der.Index) (p : M) :
    Values.derivative b (valuesAt C p) = C.value der b p := by
  rcases b with (b | b) | b
  · rfl
  · exact TA_value C b p
  · rfl

theorem generator_value (b : temporalFamily.Index) (p : M) :
    Values.generator b (valuesAt C p) = C.value temporalFamily b p := by
  rcases b with b | b
  · exact congrArg₂ (· * ·) (potential_value C b.1 p) (derivative_value C b.2 p)
  · exact congrArg₂ (· * ·) (congrArg₂ (· * ·) (potential_value C b.1.1 p)
      (potential_value C b.1.2 p)) (connection_value C b.2 p)

theorem signed_value (L : SignedList temporalFamily) (p : M) :
    Values.signed L (valuesAt C p) = C.signed L p := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    change ((x.1 : ℤ) : ℝ) * Values.generator x.2 (valuesAt C p) + Values.signed L (valuesAt C p) =
      ((x.1 : ℤ) : ℝ) * C.value temporalFamily x.2 p + C.signed L p
    rw [ih,generator_value]

end Evaluation

/-- The class of `st:fd175-1:A0-source`, `ΔA₀ ∈ W (𝐑,dA,dA₀) + W 𝒜²`. The linear map contains the
coefficients and is chosen before the slab. -/
theorem source_class : ∃ Φ : (_ → ℝ) →ₗ[ℝ] Unit × Fin 4 × Fin 4 → ℝ,
    ∀ {E : Type u₁} {H : Type u₂} {M : Type u₃} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
      {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
      (C : Setting I g t), C.metric.Vacuum → C.Coulomb → ∀ p,
        (fun b : Unit × Fin 4 × Fin 4 => C.lap (fun q => C.A 0 q b.2.1 b.2.2) p) =
          Φ (Values.products (valuesAt C p)) := by
  obtain ⟨L,-,-,h⟩ := Connection.temporal_connection.{u₃,u₁,u₂}
  obtain ⟨Φ,hΦ⟩ := exists_linear (U := Values.products)
    (W := fun v (b : Unit × Fin 4 × Fin 4) => Values.signed (L b.2.1 b.2.2) v)
    fun b => Values.signed_mem _
  refine ⟨Φ,fun C hv hc p => .trans (funext fun b => ?_) (hΦ _)⟩
  exact ((h C hv hc).1 b.2.1 b.2.2 p).trans (signed_value C _ p).symm

end Curvature.Recovery.TemporalSource
