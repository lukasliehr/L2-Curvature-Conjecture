import Curvature.Cartan.Slab

/-!
# Measurable phase families on time cuts

Definition 122.11 (`st:cartan-wave:represented`). The time mask may be
empty or a singleton. Phase values are required on the whole cut, and
frame derivatives only on the real interior. Measurability on each
moving domain is expressed using the extension by zero.
-/

open Filter MeasureTheory Set Module TopologicalSpace
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Cartan
open Angular (Sphere)
open Harmonic (X)
open Temporal (Leaf)
open Connection (Setting)

local notation "S" => 𝓘(ℝ,X)
local notation "R" => 𝓘(ℝ,ℝ)

def cutTime (D : Set ℝ) (s ε : ℝ) := D ∩ {v | 0 ≤ ε * (v-s)}

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    {t : M → ℝ} {C : Setting I g t} {J : Time.Domain} {a : J} {b : ℝ}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    {Φ : ℝ × Leaf J t a → M} {Γ : Type*} [MeasurableSpace Γ] [MeasurableSpace M]

structure PhaseFamily (_h : ReferenceSlab C J a b Φ) (C₀ : ℝ) (ν : Measure Γ) where
  sigma : SigmaFinite ν
  one_le : 1 ≤ C₀
  interval : Set ℝ
  ord : interval.OrdConnected
  subset : interval ⊆ J.carrier
  birth : Γ → J
  sign : Γ → ℝ
  signed : ∀ γ, sign γ = 1 ∨ sign γ = -1
  measurable_birth : Measurable birth
  measurable_sign : Measurable sign
  u : Γ → Sphere → M → ℝ
  B : Γ → Sphere → M → ℝ
  L : Γ → Sphere → ∀ p : M, TangentSpace I p
  measurable_u : Measurable (fun z : (Γ × Sphere) × M =>
    (t ⁻¹' cutTime interval (birth z.1.1).val (sign z.1.1)).indicator (u z.1.1 z.1.2) z.2)
  smooth : ∀ γ w, ContMDiffOn I R ∞ (u γ w)
    (t ⁻¹' interior (cutTime interval (birth γ).val (sign γ)))
  measurable_deriv : ∀ i, Measurable (fun z : (Γ × Sphere) × M =>
    (t ⁻¹' interior (cutTime interval (birth z.1.1).val (sign z.1.1))).indicator
      (Connection.D I (C.e i) (u z.1.1 z.1.2)) z.2)
  bounds : ∀ γ w p, t p ∈ interior (cutTime interval (birth γ).val (sign γ)) →
    C₀⁻¹ ≤ B γ w p ∧ B γ w p ≤ C₀
  differential : ∀ γ w p, t p ∈ interior (cutTime interval (birth γ).val (sign γ)) →
    ∀ v, mvfderiv I (u γ w) p v = (B γ w p)⁻¹ * g p (L γ w p) v
  null : ∀ γ w p, t p ∈ interior (cutTime interval (birth γ).val (sign γ)) →
    g p (L γ w p) (L γ w p) = 0
  normalized : ∀ γ w p, t p ∈ interior (cutTime interval (birth γ).val (sign γ)) →
    g p (L γ w p) (normal I g t p) = -1

namespace PhaseFamily
variable {h : ReferenceSlab C J a b Φ} {C₀ : ℝ} {ν : Measure Γ}
    (P : PhaseFamily h C₀ ν) (γ : Γ) (w : Sphere)

abbrev cut : Set ℝ := cutTime P.interval (P.birth γ).val (P.sign γ)

theorem cut_sub : P.cut γ ⊆ J.carrier := inter_subset_left.trans P.subset

theorem cut_eq :
    P.cut γ = P.interval ∩ if P.sign γ = 1 then Ici (P.birth γ).val else Iic (P.birth γ).val := by
  rcases P.signed γ with hp | hp <;> ext x <;>
    simp [cut, cutTime, hp, sub_nonneg, show (-1:ℝ) ≠ 1 by norm_num]

theorem cut_ord : (P.cut γ).OrdConnected := by
  rw [P.cut_eq]
  exact P.ord.inter (by split <;> infer_instance)

theorem cut_interior : interior (P.cut γ) =
    interior P.interval ∩ {s | 0 < P.sign γ * (s - (P.birth γ).val)} := by
  rw [P.cut_eq,interior_inter]
  rcases P.signed γ with hp | hp <;> ext x <;>
    simp [hp, sub_pos, show (-1:ℝ) ≠ 1 by norm_num]

theorem positive (p : M) (hp : t p ∈ interior (P.cut γ)) : 0 < P.B γ w p :=
  (inv_pos.mpr (zero_lt_one.trans_le P.one_le)).trans_le (P.bounds γ w p hp).1

theorem time (p : M) (hp : t p ∈ interior (P.cut γ)) :
    C.T (P.u γ w) p = -(P.B γ w p)⁻¹ := by
  rw [Setting.T, Connection.D, C.e_zero, P.differential _ _ _ hp, P.normalized _ _ _ hp, mul_neg_one]

theorem determined (p : M) (hp : t p ∈ interior (P.cut γ)) :
    P.B γ w p = (-C.T (P.u γ w) p)⁻¹ ∧
    P.L γ w p = P.B γ w p • gradient I g (P.u γ w) p := by
  refine ⟨by rw [P.time _ _ _ hp, neg_neg, inv_inv], ?_⟩
  apply C.metric.nondegenerate
  apply ContinuousLinearMap.ext
  intro v
  rw [map_smul (g _),smul_apply,smul_eq_mul,C.metric.gradient_pairing,
    P.differential _ _ _ hp, mul_inv_cancel_left₀ (P.positive _ _ _ hp).ne']

end PhaseFamily
end Curvature.Cartan
