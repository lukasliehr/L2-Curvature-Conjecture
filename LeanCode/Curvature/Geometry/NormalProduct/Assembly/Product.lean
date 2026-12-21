import Curvature.Geometry.NormalProduct.Assembly.Inverse

/-!
# Smooth labelled products are normal parametrizations

The smooth chart representatives give all mixed derivatives on the
allowed side. Invertibility gives the spatial immersion and the
inverse clock and label formulas give the homeomorphism. Uniqueness
among all normal parametrizations only uses the orbit equation.

See `st:main:normal-product`.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Temporal
open Harmonic (X)

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace X N]
    {I : ModelWithCorners ℝ E H} {g : BilinearField I M}
    {J : Time.Domain} {t : M → ℝ} [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]
    [∀ s : J, ChartedSpace X (Leaf J t s)] [IsManifold 𝓘(ℝ,X) ∞ N]
    (h : Space I g J t) (ht : SmoothScalar I t)
    (hall : ∀ s ∈ J.carrier, Causal.Cauchy I g (normal I g t) (I.boundary M) t s)
    {s : J}

local notation "S" => 𝓘(ℝ,X)

namespace Space

variable (d : N ≃ₘ^∞⟮S,S⟯ Leaf J t s)

theorem product : NormalLapse.Product (V := X) I g J t (h.labelled ht hall d) := by
  let e := h.productHomeomorph ht hall d
  exact ⟨h.slab.dimension,h.slab.spatial,h.slab.metric,h.atlas,ht,h.slab.timelike,
    e.isEmbedding,e.surjective,fun _ hr x => h.trajectory_level ht hall (d x).val hr,
    fun _ hχ _ hr _ hx _ ha => h.labelled_chart ht hall d hχ hr hx ha,
    fun _ hr x _ ha => (h.trajectory_orbit ht hall (d x).val).chart_deriv hr ha⟩

theorem parametrization : Parametrization I g J t (h.labelled ht hall d) := by
  have P := h.product ht hall d
  have hι : ContMDiff S I ∞ (fun x => (d x).val) := (h.slab.smooth s).comp d.contMDiff
  exact ⟨P.embedding,P.onto,P.level,fun _ hr => P.leaf_smooth hr,
    fun _ hr => P.leaf_injective hr,
    fun _ hχ a => h.trajectory_regular ht hall hι hχ a,P.velocity⟩

omit [IsManifold 𝓘(ℝ,X) ∞ N] in
theorem inverse_label (P : Parametrization I g J t (h.labelled ht hall d)) :
    P.label = h.returnLabel ht hall d := by
  funext p
  obtain ⟨⟨r,x⟩,rfl⟩ := P.homeo.surjective p
  exact (P.label_map r x).trans (h.return_labelled ht hall d r.property x).symm

omit [IsManifold 𝓘(ℝ,X) ∞ N] in
theorem inverse_formula (P : Parametrization I g J t (h.labelled ht hall d)) (q : M) :
    P.homeo.symm q = (⟨t q,h.slab.values q⟩,d.symm (h.evaluate ht hall s q)) :=
  Prod.ext (Subtype.ext (P.fst_inverse q)) (congrFun (h.inverse_label ht hall d P) q)

include h ht in
theorem unique_product {F G : ℝ × N → M}
    (P : Parametrization I g J t F) (Q : Parametrization I g J t G)
    (he : ∀ x, F (s,x) = G (s,x)) : EqOn F G (J.carrier ×ˢ univ) := by
  rintro ⟨r,x⟩ hr
  exact (P.orbit x).agree (Q.orbit x) h ht J.connected J.connected
    s.property s.property (he x) ⟨hr.1,hr.1⟩

end Space

/-- Smoothness and uniqueness asserted in addition to the two
product records in the normal product theorem. -/
abbrev ProductConclusion (I : ModelWithCorners ℝ E H) (g : BilinearField I M) (J : Time.Domain)
    (t : M → ℝ) (s : J) (ι : N → M) (F : ℝ × N → M) : Prop :=
  Parametrization I g J t F ∧ NormalLapse.Product (V := X) I g J t F ∧
  (∀ x, F (s,x) = ι x) ∧
  (∀ P : Parametrization I g J t F, SmoothInverse I t P.label ∧ ContMDiff I S ∞ P.label) ∧
  ∀ G, Parametrization I g J t G → (∀ x, G (s,x) = ι x) → EqOn G F (J.carrier ×ˢ univ)

theorem Space.labelled_product (d : N ≃ₘ^∞⟮S,S⟯ Leaf J t s) :
    ProductConclusion I g J t s (fun x => (d x).val) (h.labelled ht hall d) := by
  have P := h.parametrization ht hall d
  refine ⟨P,h.product ht hall d,h.labelled_start ht hall d,?_,?_⟩
  · intro Q
    rw [h.inverse_label ht hall d Q]
    exact ⟨h.inverse_smooth ht hall d,h.returnLabel_smooth ht hall d⟩
  · intro G Q he
    exact h.unique_product ht (s := s) Q P (fun x => (he x).trans (h.labelled_start ht hall d x).symm)

end Curvature.Temporal
