import Curvature.LowReference.CollarClasses
import Curvature.Strategy.NormalGraph.CollarSetting
import Curvature.Terminal.InitialCoordinates

/-!
# Cartesian coefficient data for crossing

Definition `st:fd180-4:crossing-coefficients`. The labels of a smooth admissible normalized maximal
development have a global chart `x`, and the leaf tensors are pulled back by `X_t ∘ x⁻¹`. On a time
interval `[a,b]` the coefficient data are a comparison of the metric with the Euclidean metric, a
lower bound of the lapse, smooth paths of `g`, `g⁻¹`, `n`, `n⁻¹` into every `C_b^j` and of `D_x g`,
`D_x n`, `k` into every `H^j(dx)`, and a uniform tail. The norms are the sums over the multi-indices
of suprema and of `L²(dx)` norms, with derivatives within the interval. The paths of class `C^∞` are
exactly those of every finite order.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Manifold Topology Matrix.Norms.Frobenius
open scoped Curvature.Coulomb
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.LowReference

open Bel (ChartPoint)
open Connection.Buffer (Cb H)
open Connection.Fermi (ProductPaths)
open Coulomb (Mat₃)
open Coulomb.Window (BoundedPath SobolevPath)
open Harmonic (X)
open MetricWeights (Comparable)
open Optical.Lapse (Framed)
open Sobolev (classicalGradient)
open Strategy.NormalGraph (Collar SpaceData labelProduct label_product metricArray secondArray)
open Temporal (Leaf inclusion)
open Terminal (InitialCoordinates components)

local notation "S₃" => 𝓘(ℝ,X)

/-! ### Orders in time and shorter intervals -/

section Orders

variable {V : Type*} [NormedAddCommGroup V] {a b a' b' : ℝ} {j : ℕ} {f : ℝ → X → V}

theorem path_restrict {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {y : ℝ → Y} {k : ℕ∞}
    (hab : a < b) (hab' : a' < b') (hs : Icc a' b' ⊆ Icc a b) (h : Connection.Buffer.Path a b k y) :
    Connection.Buffer.Path a' b' k y := by
  rw [Connection.Buffer.Path, if_neg hab.ne] at h
  rw [Connection.Buffer.Path, if_neg hab'.ne]
  exact h.mono hs

/-- A path into `C_b^j` is smooth in time if it has every finite order. -/
theorem boundedPath_orders [NormedSpace ℝ V] (hab : a < b) :
    BoundedPath a b ⊤ j f ↔ ∀ r : ℕ, BoundedPath a b r j f := by
  constructor
  · rintro ⟨F, hF, he⟩ r
    rw [Connection.Buffer.Path, if_neg hab.ne] at hF
    refine ⟨F, ?_, he⟩
    rw [Connection.Buffer.Path, if_neg hab.ne]
    exact hF.of_le (mod_cast le_top)
  · intro h
    obtain ⟨F, -, he⟩ := h 0
    refine ⟨F, ?_, he⟩
    rw [Connection.Buffer.Path, if_neg hab.ne]
    refine contDiffOn_infty.mpr fun r => ?_
    obtain ⟨G, hG, hg⟩ := h r
    rw [Connection.Buffer.Path, if_neg hab.ne] at hG
    exact hG.congr fun t ht => Cb.ext ((he t ht).trans (hg t ht).symm)

theorem boundedPath_restrict [NormedSpace ℝ V] {k : ℕ∞} (hab : a < b) (hab' : a' < b')
    (hs : Icc a' b' ⊆ Icc a b) (h : BoundedPath a b k j f) : BoundedPath a' b' k j f :=
  h.imp fun _ hF => ⟨path_restrict hab hab' hs hF.1, fun t ht => hF.2 t (hs ht)⟩

variable [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- A path into `H^j` is smooth in time if it has every finite order. -/
theorem sobolevPath_orders (hab : a < b) :
    SobolevPath a b ⊤ j f ↔ ∀ r : ℕ, SobolevPath a b r j f := by
  constructor
  · rintro ⟨F, hF, he⟩ r
    rw [Connection.Buffer.Path, if_neg hab.ne] at hF
    refine ⟨F, ?_, he⟩
    rw [Connection.Buffer.Path, if_neg hab.ne]
    exact hF.of_le (mod_cast le_top)
  · intro h
    obtain ⟨F, -, he⟩ := h 0
    refine ⟨F, ?_, he⟩
    rw [Connection.Buffer.Path, if_neg hab.ne]
    refine contDiffOn_infty.mpr fun r => ?_
    obtain ⟨G, hG, hg⟩ := h r
    rw [Connection.Buffer.Path, if_neg hab.ne] at hG
    exact hG.congr fun t ht => H.ext (Lp.ext ((he t ht).trans (hg t ht).symm))

theorem sobolevPath_restrict {k : ℕ∞} (hab : a < b) (hab' : a' < b')
    (hs : Icc a' b' ⊆ Icc a b) (h : SobolevPath a b k j f) : SobolevPath a' b' k j f :=
  h.imp fun _ hF => ⟨path_restrict hab hab' hs hF.1, fun t ht => hF.2 t (hs ht)⟩

end Orders

/-! ### The coefficient bounds of a product `[a,b] × ℝ³` -/

/-- The bounds of `st:fd180-4:crossing-coefficients` with the constants `l` and `ν`, for the metrics
`g t`, the lapse `n t` and the second forms `k t` of the leaves in the coordinates of `ℝ³`. -/
structure CoefficientBounds (a b l ν : ℝ) (g : ℝ → BilinearField 𝓘(ℝ,X) X) (n : ℝ → X → ℝ)
    (k : ℝ → BilinearField 𝓘(ℝ,X) X) : Prop where
  one_le : 1 ≤ l
  lower : ν ∈ Ioc (0:ℝ) 1
  comparable : ∀ t ∈ Icc a b, Comparable (g t) l
  lapse : ∀ t ∈ Icc a b, ∀ z, n t z ∈ Icc ν 1
  bounded_metric : ∀ j, BoundedPath a b ⊤ j fun t => components (g t)
  bounded_inverse : ∀ j, BoundedPath a b ⊤ j fun t z => (components (g t) z)⁻¹
  bounded_lapse : ∀ j, BoundedPath a b ⊤ j n
  bounded_reciprocal : ∀ j, BoundedPath a b ⊤ j fun t z => (n t z)⁻¹
  metric_path : ∀ j, SobolevPath a b ⊤ j fun t => classicalGradient (components (g t))
  lapse_path : ∀ j, SobolevPath a b ⊤ j fun t => classicalGradient (n t)
  second_path : ∀ j, SobolevPath a b ⊤ j fun t => components (k t)
  tail : Tendsto (fun R : ℝ => ⨆ t ∈ Icc a b,
    eLpNorm (fun z => components (g t) z - 1) ⊤ (volume.restrict {z : X | R < ‖z‖}) +
      eLpNorm (classicalGradient (components (g t))) 3 (volume.restrict {z : X | R < ‖z‖}))
    atTop (𝓝 0)

namespace CoefficientBounds

variable {a b l ν : ℝ} {g g' : ℝ → BilinearField 𝓘(ℝ,X) X} {n n' : ℝ → X → ℝ}
  {k k' : ℝ → BilinearField 𝓘(ℝ,X) X}

/-- The bounds only involve the fields on the interval. -/
theorem congr (h : CoefficientBounds a b l ν g n k) (hg : ∀ t ∈ Icc a b, g' t = g t)
    (hn : ∀ t ∈ Icc a b, n' t = n t) (hk : ∀ t ∈ Icc a b, k' t = k t) :
    CoefficientBounds a b l ν g' n' k' where
  one_le := h.one_le
  lower := h.lower
  comparable t ht := by
    rw [hg t ht]
    exact h.comparable t ht
  lapse t ht := by
    rw [hn t ht]
    exact h.lapse t ht
  bounded_metric j := (h.bounded_metric j).congr fun t ht => by rw [hg t ht]
  bounded_inverse j := (h.bounded_inverse j).congr fun t ht => by rw [hg t ht]
  bounded_lapse j := (h.bounded_lapse j).congr fun t ht => hn t ht
  bounded_reciprocal j := (h.bounded_reciprocal j).congr fun t ht => by rw [hn t ht]
  metric_path j := (h.metric_path j).congr fun t ht => by rw [hg t ht]
  lapse_path j := (h.lapse_path j).congr fun t ht => by rw [hn t ht]
  second_path j := (h.second_path j).congr fun t ht => by rw [hk t ht]
  tail := by
    refine h.tail.congr fun R => biSup_congr fun t ht => ?_
    rw [hg t ht]

/-- The bounds restrict to every shorter interval of positive length, with the same constants. -/
theorem restrict {a' b' : ℝ} (h : CoefficientBounds a b l ν g n k) (hab : a < b) (hab' : a' < b')
    (hs : Icc a' b' ⊆ Icc a b) : CoefficientBounds a' b' l ν g n k where
  one_le := h.one_le
  lower := h.lower
  comparable t ht := h.comparable t (hs ht)
  lapse t ht := h.lapse t (hs ht)
  bounded_metric j := boundedPath_restrict hab hab' hs (h.bounded_metric j)
  bounded_inverse j := boundedPath_restrict hab hab' hs (h.bounded_inverse j)
  bounded_lapse j := boundedPath_restrict hab hab' hs (h.bounded_lapse j)
  bounded_reciprocal j := boundedPath_restrict hab hab' hs (h.bounded_reciprocal j)
  metric_path j := sobolevPath_restrict hab hab' hs (h.metric_path j)
  lapse_path j := sobolevPath_restrict hab hab' hs (h.lapse_path j)
  second_path j := sobolevPath_restrict hab hab' hs (h.second_path j)
  tail := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h.tail
    (fun _ => zero_le) fun _ => biSup_mono fun _ ht => hs ht

end CoefficientBounds

/-! ### Framed products -/

section FramedProduct

variable {S a b l ν : ℝ} (B : Framed S)

/-- The second forms of the leaves of a framed product. -/
def framedSecond (t : ℝ) : BilinearField 𝓘(ℝ,X) X := fun x => B.product.k (t,x)

theorem components_metric (t : ℝ) : components (B.leafMetric t) = metricArray B t := rfl

theorem components_second (t : ℝ) : components (framedSecond B t) = secondArray B t := by
  funext x
  ext i j
  exact B.product_k (t,x) _ _

variable {B}

/-- A member of the collar cover of a framed product has these bounds. -/
theorem collar_coefficients (C : Collar B a b) (hab : a < b) :
    CoefficientBounds a b C.P C.c B.leafMetric (fun t x => B.n (t,x)) (framedSecond B) where
  one_le := C.one_le
  lower := ⟨C.c_pos, (C.lapse a (left_mem_Icc.mpr hab.le) 0).1.trans
    (C.lapse a (left_mem_Icc.mpr hab.le) 0).2⟩
  comparable := C.comparable
  lapse := C.lapse
  bounded_metric := C.bounded_metric
  bounded_inverse := C.bounded_inverse
  bounded_lapse := C.bounded_lapse
  bounded_reciprocal := C.bounded_reciprocal
  metric_path := C.metric_path
  lapse_path := C.lapse_path
  second_path j := by
    simp only [components_second]
    exact C.second_path j
  tail := C.tail

/-- The bounds of a framed product are the coefficient paths of the Fermi lemma. -/
theorem CoefficientBounds.productPaths
    (h : CoefficientBounds a b l ν B.leafMetric (fun t x => B.n (t,x)) (framedSecond B))
    (hab : a < b) (hs : Icc a b ⊆ Icc 0 S) :
    ProductPaths (LowReference.restrict B hab hs) a b l ν where
  lt := hab
  carrier := rfl
  one_le := h.one_le
  pos := h.lower.1
  comparable r x v := h.comparable r.val r.property x v
  lapse := h.lapse
  bounded_metric r := (h.bounded_metric r).congr fun t _ =>
    funext fun x => restrict_array hab hs t x
  bounded_inverse r := (h.bounded_inverse r).congr fun t _ =>
    funext fun x => congrArg (·⁻¹) (restrict_array hab hs t x)
  bounded_lapse := h.bounded_lapse
  bounded_reciprocal := h.bounded_reciprocal
  metric_path r := (h.metric_path r).congr fun _ _ =>
    congrArg classicalGradient (funext fun x => restrict_array hab hs _ x)
  lapse_path := h.lapse_path
  second_path r := by
    have h₁ := h.second_path r
    simp only [components_second] at h₁
    exact h₁.congr fun _ ht => funext fun x => restrict_second hab hs ht x

end FramedProduct

/-! ### Developments in one global chart of the labels -/

section Development

universe u

variable {D : MaximalData.{u}} {E K M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace K] [TopologicalSpace M] [ChartedSpace K M]
    {I : ModelWithCorners ℝ E K} [IsManifold I ∞ M] [T2Space M] [SecondCountableTopology M]
    {J : Time.Forward} {h : BilinearField I M} {t : M → ℝ} {ι : D.M → M} {F : ℝ × D.M → M}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold 𝓘(ℝ,X) ∞ (Leaf J.toDomain t s)]
    (d : Development D I J h t ι F) (x : D.M ≃ₘ^∞⟮𝓘(ℝ,X),𝓘(ℝ,X)⟯ X)

/-- The metric of the leaf at time s in the chart. -/
def chartMetric (s : ℝ) : BilinearField 𝓘(ℝ,X) X :=
  inducedField S₃ S₃ x.symm (d.product.metric s)

/-- The second form of the leaf at time s in the chart. -/
def chartSecond (s : ℝ) : BilinearField 𝓘(ℝ,X) X :=
  inducedField S₃ S₃ x.symm (d.product.second d.space s)

variable (I h t F) in
/-- The lapse in the coordinate product `(s,z) ↦ X(s,x⁻¹(z))`. -/
def chartLapse (s : ℝ) (z : X) : ℝ := lapse I h t (F (s,x.symm z))

/-- The leaf tensors are pulled back by the diffeomorphism `X_s ∘ x⁻¹` onto the full fibre, and the
lapse is evaluated along it. -/
theorem chart_fields (s : J) :
    chartMetric d x s = inducedField S₃ S₃ (x.symm.trans (d.slice s))
        (inducedField S₃ I (inclusion J.toDomain t s) h) ∧
      chartSecond d x s = inducedField S₃ S₃ (x.symm.trans (d.slice s)) (d.space.spacelike s).k ∧
      ∀ z, (x.symm.trans (d.slice s) z).val = F (s,x.symm z) ∧
        chartLapse I h t F x s z = lapse I h t (x.symm.trans (d.slice s) z).val := by
  refine ⟨?_, ?_, fun z => ⟨rfl, rfl⟩⟩
  · rw [chartMetric, d.product.metric_pullback d.space s]
    exact IsometricPullback.induced_comp x.symm.contMDiff (d.product.map_smooth d.space s) _
  · rw [chartSecond, d.product.second_pullback d.space s]
    exact IsometricPullback.induced_comp x.symm.contMDiff (d.product.map_smooth d.space s) _

/-- **Definition** `st:fd180-4:crossing-coefficients`. The coefficient data with constants `l`, `ν`
on the interval `[a,b]` of the original normal product, in the global chart `x` of the labels. -/
structure CrossingCoefficients (a b l ν : ℝ) : Prop extends
    CoefficientBounds a b l ν (chartMetric d x) (chartLapse I h t F x) (chartSecond d x) where
  smooth : d.Smooth
  admissible : d.Admissible
  lt : a < b
  subset : Icc a b ⊆ J.carrier

variable {d x} {a b l ν : ℝ}

/-- The data restrict to every shorter interval of positive length. -/
theorem CrossingCoefficients.shorten {a' b' : ℝ} (H : CrossingCoefficients d x a b l ν)
    (hab' : a' < b') (hs : Icc a' b' ⊆ Icc a b) : CrossingCoefficients d x a' b' l ν where
  toCoefficientBounds := H.toCoefficientBounds.restrict H.lt hab' hs
  smooth := H.smooth
  admissible := H.admissible
  lt := hab'
  subset := hs.trans H.subset

/-- The chart of initial coordinate data identifies the labels with `ℝ³`. The data in this chart
are those of the development with labels `ℝ³` in the identity chart. -/
theorem crossing_relabel {Λ₀ : ℝ} (C : InitialCoordinates D Λ₀) (d : Development D I J h t ι F) :
    CrossingCoefficients (C.development d) (Diffeomorph.refl S₃ X ∞) a b l ν ↔
      CrossingCoefficients d C.x a b l ν := by
  have key (s : J) : chartMetric (C.development d) (Diffeomorph.refl S₃ X ∞) s =
      chartMetric d C.x s ∧ chartSecond (C.development d) (Diffeomorph.refl S₃ X ∞) s =
        chartSecond d C.x s := by
    obtain ⟨h₁, h₂, -⟩ := chart_fields (C.development d) (Diffeomorph.refl S₃ X ∞) s
    obtain ⟨h₃, h₄, -⟩ := chart_fields d C.x s
    exact ⟨h₁.trans h₃.symm, h₂.trans h₄.symm⟩
  constructor <;> intro H
  · exact ⟨H.toCoefficientBounds.congr (fun s hs => (key ⟨s, H.subset hs⟩).1.symm)
      (fun _ _ => rfl) fun s hs => (key ⟨s, H.subset hs⟩).2.symm,
      H.smooth, H.admissible, H.lt, H.subset⟩
  · exact ⟨H.toCoefficientBounds.congr (fun s hs => (key ⟨s, H.subset hs⟩).1)
      (fun _ _ => rfl) fun s hs => (key ⟨s, H.subset hs⟩).2,
      H.smooth, H.admissible, H.lt, H.subset⟩

end Development

/-! ### The framed product of a development with labels `ℝ³` -/

section Labels

universe v

local notation "A₄" => 𝓡∂ 4

variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
    [IsManifold (𝓡∂ 4) ∞ M] [T2Space M] [SecondCountableTopology M]
    {T : ℝ} (hT : 0 < T) {g : BilinearField A₄ M} {t : M → ℝ}
    [∀ s : Restart.GraphSlab.interval hT,
      ChartedSpace X (Leaf (Restart.GraphSlab.interval hT).toDomain t s)]
    [∀ s : Restart.GraphSlab.interval hT,
      IsManifold S₃ ∞ (Leaf (Restart.GraphSlab.interval hT).toDomain t s)]
    {g₀ k₀ : BilinearField S₃ X} {H : SpaceData g₀ k₀} {ι : X → M} {F : ℝ × X → M}
    (d : Development H.datum A₄ (Restart.GraphSlab.interval hT) g t ι F) (hd : d.Smooth)
    (e : ∀ p : M, Basis (Fin 4) ℝ (TangentSpace A₄ p))
    (orthonormal : ∀ p, Observer.LorentzFrame (g p).toBilinForm (e p) 0)
    (first : ∀ p, e p 0 = normal A₄ g t p) (smooth : ∀ i, SmoothField A₄ (fun p => e p i))
    {a b l ν : ℝ}

theorem induced_refl (B : BilinearField 𝓘(ℝ,X) X) :
    inducedField S₃ S₃ (Diffeomorph.refl S₃ X ∞).symm B = B := by
  funext y
  ext v w
  rw [inducedField_apply]
  change B y (mfderiv S₃ S₃ id y v) (mfderiv S₃ S₃ id y w) = _
  rw [mfderiv_id]
  rfl

/-- For a development with labels `ℝ³` and any smooth adapted frame the data in the identity chart
are the bounds of the framed label product. -/
theorem crossing_framed :
    CrossingCoefficients d (Diffeomorph.refl S₃ X ∞) a b l ν ↔
      d.Admissible ∧ a < b ∧ Icc a b ⊆ Icc 0 T ∧
        CoefficientBounds a b l ν (labelProduct hT d hd e orthonormal first smooth).leafMetric
          (fun s x => (labelProduct hT d hd e orthonormal first smooth).n (s,x))
          (framedSecond (labelProduct hT d hd e orthonormal first smooth)) := by
  have hm (s : ℝ) : chartMetric d (Diffeomorph.refl S₃ X ∞) s =
      (labelProduct hT d hd e orthonormal first smooth).leafMetric s := induced_refl _
  have hk (s : ℝ) (hs : s ∈ Icc 0 T) : chartSecond d (Diffeomorph.refl S₃ X ∞) s =
      framedSecond (labelProduct hT d hd e orthonormal first smooth) s := by
    rw [chartSecond, induced_refl, d.product.second_pullback d.space ⟨s, hs⟩]
    have h₁ := (Strategy.NormalGraph.collar_labels hT d hd ⟨s, hs⟩).2.2.2.2.1
    refine Eq.trans h₁.symm (funext fun x => ?_)
    ext u v
    have h₂ := (Strategy.NormalGraph.collar_basis hT d hd e orthonormal first smooth
      (z := (s,x)) ⟨hs, mem_univ _⟩).2.2.2.2.2.2.2.2.2.2.2 u v
    exact h₂.symm.trans (Framed.product_k _ (s,x) u v).symm
  constructor
  · intro H
    exact ⟨H.admissible, H.lt, H.subset, H.toCoefficientBounds.congr (fun s _ => (hm s).symm)
      (fun _ _ => rfl) fun s hs => (hk s (H.subset hs)).symm⟩
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    exact ⟨h₄.congr (fun s _ => hm s) (fun _ _ => rfl) fun s hs => hk s (h₃ hs), hd, h₁, h₂, h₃⟩

end Labels

end Curvature.LowReference
