import Curvature.Connection.Entries
import Curvature.Geometry.MaximalSlab.Flow
import Curvature.Geometry.NormalLapse.Pullback

/-!
# Reference slabs

Definition 122.7 (`st:cartan-wave:slab`), items (1)–(3). All normal
product identities refer to the supplied diffeomorphism. Its total
representative is constrained only over the given clock interval.
The frame need not extend off the boundary in the same gauge.
-/

open Filter Module Set MeasureTheory
open scoped ContDiff Manifold Topology ENNReal
noncomputable section

namespace Curvature.Cartan
open Harmonic (X)
open Temporal (Leaf inclusion)
open Connection (Setting)

local notation "S" => 𝓘(ℝ,X)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    {t : M → ℝ}

/-- The product record implements a smooth diffeomorphism by open chart
extensions with invertible differential on the given side. Its velocity
condition uses the within-interval derivative. Completeness is imposed on
the actual boundaryless levels. No Cauchy condition or normalization at
infinity is used here. -/
structure ReferenceSlab (C : Setting I g t) (J : Time.Domain) (a : J) (b : ℝ)
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    (Φ : ℝ × Leaf J t a → M) : Prop where
  interval : J.carrier = Icc a.val b
  width : b - a.val ≤ 1
  product : NormalLapse.Product (V := X) I g J t Φ
  vacuum : C.metric.Vacuum
  lapse_le : ∀ p : M, lapse I g t p ≤ 1
  level : ∀ s : J, Connection.Level I S t s.val (inclusion J t s)
  complete : ∀ s : J, (C.spatial (level s)).LengthComplete
  coulomb : C.Coulomb

namespace ReferenceSlab

variable {C : Setting I g t} {J : Time.Domain} {a : J} {b : ℝ}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    {Φ : ℝ × Leaf J t a → M} (h : ReferenceSlab C J a b Φ)

include h

theorem lt : a.val < b := by
  obtain ⟨x,hx,y,hy,hxy⟩ := J.proper
  rw [h.interval] at hx hy
  exact hx.1.trans_lt (hxy.trans_le hy.2)

theorem slab : Coarea.TemporalSlab (V := X) I g J t (Leaf J t) (inclusion J t) :=
  ⟨C.dim,by simp [X],C.metric,h.product.clock_smooth.of_le (by simp),C.timelike,
    h.product.values,h.product.interior_iff,fun r => (h.level r).full,
    fun r => (h.level r).embedding,fun r => (h.level r).smooth,
    fun r => (h.level r).injective⟩

theorem interior_iff (p : M) : I.IsInteriorPoint p ↔ a.val < t p ∧ t p < b := by
  conv_lhs => rw [h.slab.interior,h.interval,interior_Icc]
  rfl

theorem boundary_iff (p : M) : I.IsBoundaryPoint p ↔ t p = a.val ∨ t p = b := by
  have hp := h.product.values p
  rw [h.interval] at hp
  rw [ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint,h.interior_iff,
    not_and_or, not_lt, not_lt]
  exact or_congr ⟨fun h₀ => le_antisymm h₀ hp.1,fun h₀ => h₀.le⟩
    ⟨fun h₀ => le_antisymm hp.2 h₀,fun h₀ => h₀.ge⟩

theorem boundary : I.boundary M = t ⁻¹' {a.val,b} := by
  ext p
  exact h.boundary_iff p

theorem tangent (s : J) (p : Leaf J t s) :
    LinearMap.range (mfderiv S I (inclusion J t s) p).toLinearMap =
      LinearMap.ker (mvfderiv I t p.val).toLinearMap :=
  h.slab.tangent_eq_ker s p

/-- The spatial columns of the original normal product span the entire
clock kernel. This also covers both endpoint leaves. -/
theorem product_tangent (s : J) (x : Leaf J t a) :
    LinearMap.range (mfderiv S I (NormalLapse.leaf Φ s.val) x).toLinearMap =
      LinearMap.ker (mvfderiv I t (Φ (s.val,x))).toLinearMap :=
  h.product.slab.tangent_eq_ker s x

theorem product_metric (s : J) (x : Leaf J t a) (u : TangentSpace S x) :
    let p := Φ (s.val,x)
    g p (normalVelocity I g t p) (normalVelocity I g t p) = -(lapse I g t p)^2 ∧
    g p (normalVelocity I g t p) (mfderiv S I (NormalLapse.leaf Φ s.val) x u) = 0 := by
  let p := Φ (s.val,x)
  have he : g p (normal I g t p) (mfderiv S I (NormalLapse.leaf Φ s.val) x u) = 0 :=
    C.metric.normal_orthogonal (h.product.slab.dt_slice s x u)
  change g p _ _ = _ ∧ g p _ _ = _
  rw [normalVelocity,map_smul (g p),smul_apply,map_smul,normal_unit (C.timelike p),
    smul_apply,he,smul_zero]
  exact ⟨by simp only [smul_eq_mul]; ring,rfl⟩

theorem clock_square (p : M) :
    0 < lapse I g t p ∧ lapse I g t p ≤ 1 ∧
      clockSquare I g t p = -((lapse I g t p)^2)⁻¹ ∧ clockSquare I g t p < 0 := by
  rw [lapse_sq (C.timelike p), inv_inv, neg_neg]
  exact ⟨h.slab.lapse_pos p,h.lapse_le p,rfl,C.timelike p⟩

theorem acceleration (s : J) (p : Leaf J t s) :
    C.acceleration p.val = mfderiv S I (inclusion J t s) p
      (gradient S (inducedField S I (inclusion J t s) g)
        (fun q => Real.log (lapse I g t q.val)) p) :=
  C.acceleration_gradient (h.level s) p

theorem coulomb_entries (s : J) (p : Leaf J t s) (i j : Spatial) :
    C.restrictDiv (h.level s) (C.Aentry i.succ j.succ) p = 0 :=
  C.coulomb_leaf _ h.coulomb p i j

end ReferenceSlab

end Curvature.Cartan
