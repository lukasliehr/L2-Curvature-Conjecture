import Curvature.Restart.EndAtlas.Basic
import Curvature.Introduction.Development.Controlled
import Curvature.Geometry.IsometricPullbacks.Metric

/-!
# An end chart transported by the normal product

Use the full interval as one chart window. The core is the inverse
image of the label core by the inverse product's spatial component.
The fibre charts are pullbacks under the inverse slice diffeomorphism.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Restart.EndAtlas
open Harmonic (X metricMatrix)
open Weighted (exterior vol)
open Temporal (Leaf)
local notation "S" => 𝓘(ℝ,X)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M]
    {D : MaximalData} {J : Time.Forward} {g : BilinearField I M}
    {t : M → ℝ} {ι : D.M → M} {F : ℝ × D.M → M}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold S ∞ (Leaf J.toDomain t s)]
    (d : Development D I J g t ι F)

namespace Product

variable (c : EndChart D.M)

def core : Set M := d.product.label ⁻¹' c.core

theorem closed : IsClosed (core d c) :=
  c.compact.isClosed.preimage d.product.homeo.symm.continuous.snd

theorem image (B : Set J) :
    d.product.homeo '' (B ×ˢ c.core) = core d c ∩ d.space.time ⁻¹' B := by
  ext p
  constructor
  · rintro ⟨⟨s,x⟩,⟨hs,hx⟩,rfl⟩
    refine ⟨?_,?_⟩
    · change d.product.label (d.product.map s x).val ∈ c.core
      rw [d.product.label_map]
      exact hx
    · change d.space.time (d.product.map s x).val ∈ B
      rw [d.space.time_leaf]
      exact hs
  · rintro ⟨hp,hs⟩
    refine ⟨(d.space.time p,d.product.label p),⟨hs,hp⟩,?_⟩
    exact (congrArg d.product.homeo (d.inverse_product p).symm).trans
      (d.product.homeo.apply_symm_apply p)

theorem compact (B : Set J) (hb : IsCompact B) : IsCompact (core d c ∩ d.space.time ⁻¹' B) :=
  (image d c B) ▸ (hb.prod c.compact).image d.product.homeo.continuous

theorem core_eq :
    core d c = F '' (J.carrier ×ˢ c.core) := by
  ext p
  constructor
  · intro hp
    refine ⟨(t p,d.product.label p),⟨d.space.slab.values p,hp⟩,?_⟩
    exact (congrArg d.product.homeo (d.inverse_product p).symm).trans
      (d.product.homeo.apply_symm_apply p)
  · rintro ⟨⟨s,x⟩,⟨hs,hx⟩,rfl⟩
    change d.product.label (d.product.map ⟨s,hs⟩ x).val ∈ c.core
    rw [d.product.label_map]
    exact hx

theorem core_compact {b : ℝ} (hJ : J.carrier = Icc 0 b) : IsCompact (core d c) := by
  have hc : IsCompact J.carrier := by rw [hJ]; exact isCompact_Icc
  have hu : IsCompact (univ : Set J) := isCompact_univ_iff.mpr (isCompact_iff_compactSpace.mp hc)
  simpa only [preimage_univ,inter_univ] using compact d c univ hu

def label (p : ↥((d.space.time ⁻¹' (univ : Set J)) \ core d c)) : c.domain :=
  ⟨d.product.label p.val,p.property.2⟩

def homeo :
    ↥((d.space.time ⁻¹' (univ : Set J)) \ core d c) ≃ₜ ↥(univ : Set J) × exterior 1 where
  toFun p := (⟨d.space.time p.val,mem_univ _⟩,c.diffeo (label d c p))
  invFun z := ⟨d.product.homeo (z.1.val,(c.diffeo.symm z.2).val),mem_univ _,by
    change d.product.label (d.product.map z.1.val (c.diffeo.symm z.2).val).val ∉ c.core
    rw [d.product.label_map]
    exact (c.diffeo.symm z.2).property⟩
  left_inv p := by
    apply Subtype.ext
    dsimp only
    rw [c.diffeo.symm_apply_apply]
    exact (congrArg d.product.homeo (d.inverse_product p.val).symm).trans
      (d.product.homeo.apply_symm_apply p.val)
  right_inv z := by
    have he : label d c
        (⟨d.product.homeo (z.1.val,(c.diffeo.symm z.2).val),mem_univ _,by
          change d.product.label (d.product.map z.1.val (c.diffeo.symm z.2).val).val ∉ c.core
          rw [d.product.label_map]
          exact (c.diffeo.symm z.2).property⟩) = c.diffeo.symm z.2 :=
      Subtype.ext (d.product.label_map _ _)
    exact Prod.ext (Subtype.ext (d.space.time_leaf z.1.val (d.product.map _ _)))
      ((congrArg c.diffeo he).trans (c.diffeo.apply_symm_apply _))
  continuous_toFun := by
    have h : Continuous (label d c) :=
      (d.product.homeo.symm.continuous.snd.comp continuous_subtype_val).subtype_mk _
    exact ((d.space.continuous_time.comp continuous_subtype_val).subtype_mk _).prodMk
      (c.diffeo.continuous.comp h)
  continuous_invFun :=
    (d.product.homeo.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp (c.diffeo.symm.continuous.comp continuous_snd)))).subtype_mk _

def region : d.space.EndRegion univ where
  nonempty := ⟨⟨0,J.zero⟩,mem_univ _⟩
  interval := ordConnected_univ
  core := core d c
  within _ _ := mem_univ _
  closed := (closed d c).preimage continuous_subtype_val
  compact B _ _ := compact d c B
  homeo := homeo d c
  clock _ := rfl

def atlas : d.space.EndAtlas univ where
  toEndRegion := region d c
  slice s := c.pull (d.slice s.val).symm
  slice_core s := by
    ext p
    change (d.slice s.val).symm p ∈ c.core ↔ d.product.label p.val ∈ c.core
    rw [d.slice_inverse]
  compatible s p := by
    change c.chart ((d.slice s.val).symm p.val) = c.chart (d.product.label p.val.val)
    rw [d.slice_inverse]

theorem metric (s : ↥(univ : Set J)) :
    EqOn ((atlas d c).metricArray s) (c.metricArray (d.product.metric s.val.val)) (exterior 1) :=
  c.pull_metricArray (d.slice s.val).symm
    (IsometricPullback.symm (d.slice s.val) (d.product.metric_pullback d.space s.val).symm)

theorem second (s : ↥(univ : Set J)) :
    EqOn ((atlas d c).secondArray s) (c.array (d.product.second d.space s.val.val)) (exterior 1) :=
  c.pull_array (d.slice s.val).symm
    (IsometricPullback.symm (d.slice s.val) (d.product.second_pullback d.space s.val).symm)

end Product

variable (A : End D) {r : ℝ} (hr : A.R < r) (Ψ : Change (r+1))

def endAtlas : d.space.EndAtlas univ := Product.atlas d (A.chart hr Ψ)

theorem core_eq :
    (endAtlas d A hr Ψ).core = F '' (J.carrier ×ˢ Green.endCap A.Φ (r+1)) :=
  Product.core_eq d (A.chart hr Ψ)

theorem core_compact {b : ℝ} (hJ : J.carrier = Icc 0 b) : IsCompact (endAtlas d A hr Ψ).core :=
  Product.core_compact d (A.chart hr Ψ) hJ

theorem homeo_eq (s : J) (x : D.M) (hx : x ∈ Green.endTail A.Φ (r+1)) :
    let p : ↥((d.space.time ⁻¹' (univ : Set J)) \ (endAtlas d A hr Ψ).core) :=
      ⟨F (s.val,x),mem_univ _,by
        change d.product.label (d.product.map s x).val ∉ Green.endCap A.Φ (r+1)
        rw [d.product.label_map]
        exact fun h => h hx⟩
    ((endAtlas d A hr Ψ).homeo p).1.val = s ∧
      ((endAtlas d A hr Ψ).homeo p).2.val = Ψ.chart (A.Φ x) := by
  refine ⟨d.space.time_leaf _ (d.product.map s x),?_⟩
  change Ψ.chart (A.Φ (d.product.label (d.product.map s x).val)) = Ψ.chart (A.Φ x)
  rw [d.product.label_map]

end Curvature.Restart.EndAtlas
