import Curvature.Strategy.NormalGraph.CollarSetting
import Curvature.Strategy.NormalGraph.GraphTransport
import Curvature.Strategy.NormalGraph.PrefixData

/-!
# The common graph on the normalized reference prefix

Theorem `st:a28-normal-graph:prefix`. The normalized joined fields of the extension theorem are the
initial datum of a smooth development over `[0,T]`. The distortion bound compares all metrics in
the normal labels with the Euclidean metric, the connection bounds control their derivatives in
`L²(dx)`, and a collar cover gives the critical bound in `L³(dx)`. Hence all leaves have the same
first and graph cap spaces.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology Matrix.Norms.Frobenius
open scoped Curvature.Coulomb
noncomputable section

namespace Curvature.Strategy.NormalGraph
open Atoms (weightedSum)
open Atoms.NormalizedWeights (scaleH scaleK)
open CapSpaces
open Extension.Classical (Choices Setup ReferenceData Sym eSym)
open Extension.Classical.Final (metricField)
open Harmonic (X volumeMeasure)
open LeafHessian (distortion)
open MetricWeights (Comparable)
open NormalLapse (leaf)
open NormalLapse.Product (G n)
open Optical (Lapse.slab)
open Restart.Completed (LeafMetrics LeafFrame Square arr₂ arr₃ frameArr)
open Restart.GraphSlab (interval)
open Sobolev (Gradient classicalGradient)
open Temporal (Leaf inclusion)
open Weighted (MemWeighted)

local notation "A₄" => 𝓡∂ 4
local notation "S₃" => 𝓘(ℝ,X)

universe u

section Spaces

variable {T : ℝ}

/-- The conclusions of `st:fd039-1:closed-graph` for one leaf: the coordinate and the slice spaces
are the same classes of pairs with equivalent norms, and each is the completion of the compact
smooth pairs. -/
def CapRealization (𝕜 : Type) [RCLike 𝕜] (η : Ioc (0:ℝ) 1) (Q L : ℝ) (Γ : LeafMetric) : Prop :=
  let E := LeafMetric.euclid
  (firstSpace 𝕜 Γ = firstSpace 𝕜 E ∧ ∀ u ∈ firstSpace 𝕜 E,
    firstSize Γ u ≤ ENNReal.ofReal (Q ^ (5/4:ℝ)) * firstSize E u ∧
      firstSize E u ≤ ENNReal.ofReal (Q ^ (5/4:ℝ)) * firstSize Γ u) ∧
  (graphSpace 𝕜 Γ = graphSpace 𝕜 E ∧ ∀ u ∈ graphSpace 𝕜 E,
    graphSize η Γ u ≤ ENNReal.ofReal (10 * (1 + 4 / √3) * Q ^ 4 * (1 + L)) * graphSize η E u ∧
      graphSize η E u ≤ ENNReal.ofReal (10 * (1 + 4 / √3) * Q ^ 4 * (1 + L)) * graphSize η Γ u) ∧
  ∀ Γ' ∈ ({E,Γ} : Set LeafMetric),
    ((∀ u : CapFirst 𝕜 Γ', ‖u‖ = 0 → u = 0) ∧ CompleteSpace (CapFirst 𝕜 Γ') ∧
      DenseRange (testFirst (𝕜 := 𝕜) Γ')) ∧
    (∀ u : CapGraph 𝕜 η Γ', ‖u‖ = 0 → u = 0) ∧ CompleteSpace (CapGraph 𝕜 η Γ') ∧
      DenseRange (testGraph (𝕜 := 𝕜) η Γ')

/-- The conclusion of `st:fd039-1:closed-graph` along paths over `[s,b]`: the Hessians for the leaf
metrics are strongly continuous in `L²(dx)`, as arrays in the Cartesian basis and in the frame. -/
def HessianPaths (𝕜 : Type) [RCLike 𝕜] (η : Ioc (0:ℝ) 1) {Q : ℝ} {γ : ℝ → X → Chart.Form X}
    (h : LeafMetrics γ 0 T Q) (E : ℝ → X → Fin 3 → X) : Prop :=
  ∀ (s b : ℝ) (hs : 0 ≤ s) (_ : s ≤ b) (hb : b ≤ T)
    (u : C(Icc s b,CapGraph 𝕜 η LeafMetric.euclid)),
    let Γ (r : Icc s b) := leafMetric h ⟨r,hs.trans r.2.1,r.2.2.trans hb⟩
    (∃ H : C(Icc s b,Square (Gradient 3 (Gradient 3 𝕜))), ∀ r,
      (H r : X → Gradient 3 (Gradient 3 𝕜)) =ᵐ[volume]
        fun x => arr₂ (hessian (Γ r) (u r).1.1 x)) ∧
    ∃ H : C(Icc s b,Square (Gradient 3 (Gradient 3 𝕜))), ∀ r,
      (H r : X → Gradient 3 (Gradient 3 𝕜)) =ᵐ[volume]
        fun x => frameArr (E r x) (hessian (Γ r) (u r).1.1 x)

end Spaces

/-- The comparison constant `Q = 2e^{2d_*}`. -/
def prefixConstant (δ : ℝ) : ℝ := 2 * Real.exp (2 * δ)

theorem one_le_prefixConstant {δ : ℝ} (hδ : 0 ≤ δ) : 1 ≤ prefixConstant δ := by
  have h := Real.one_le_exp (by positivity : 0 ≤ 2 * δ)
  rw [prefixConstant]
  linarith

section Frame

variable {T : ℝ} (B : Optical.Lapse.Framed T)

/-- The spatial frame `ê_i` in the labels. -/
def labelFrame (t : ℝ) (x : X) (i : Fin 3) : X := (B.e i.succ (t,x)).2

theorem labelFrame_eq {z : Bel.ChartPoint} (hz : z ∈ Lapse.slab T) (i : Fin 3) :
    B.e i.succ z = (0,labelFrame B z.1 z.2 i) := Prod.ext (B.spatial_time hz i) rfl

/-- The spatial frame is jointly smooth and orthonormal for the metrics in the labels. -/
theorem labelFrame_leaf : LeafFrame (fun t x => B.g (t,x)) (labelFrame B) 0 T where
  smooth := contDiffOn_pi.mpr fun i => (B.e_smooth i.succ).snd
  orthonormal _ ht _ i j := B.spatial_ortho ⟨ht,mem_univ _⟩ i j

end Frame

section Development

variable {c : Choices} {S : Setup c} {Z : ReferenceData S} {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
    [IsManifold (𝓡∂ 4) ∞ M] [T2Space M] [SecondCountableTopology M]
    {T : ℝ} (hT : 0 < T) {g : BilinearField A₄ M} {t : M → ℝ}
    [∀ s : interval hT, ChartedSpace X (Leaf (interval hT).toDomain t s)]
    [∀ s : interval hT, IsManifold S₃ ∞ (Leaf (interval hT).toDomain t s)]
    {ι : X → M} {F : ℝ × X → M}
    (d : Development (normalized_data Z hσ).1.datum A₄ (interval hT) g t ι F) (hd : d.Smooth)

include d in
/-- The metric at time zero is the normalized metric. -/
theorem prefix_initial : G A₄ g F 0 = metricField (scaleH Z.g) := d.initial_metric

/-- The distortion bound compares the metrics in the labels with the Euclidean metric. -/
theorem prefix_comparable {δ : ℝ} (hδ : 0 ≤ δ)
    (hD : distortion (label_product hT d hd) T ≤ ENNReal.ofReal δ) {s : ℝ} (hs : s ∈ Icc 0 T) :
    Comparable (G A₄ g F s) (prefixConstant δ) := by
  intro x v
  obtain ⟨h₁,h₂⟩ := metric_comparison (label_product hT d hd) rfl hδ hD hs x v
  rw [prefix_initial hσ hT d] at h₁ h₂
  obtain ⟨h₃,h₄⟩ := (normalized_data Z hσ).2 x v
  have hv := sq_nonneg ‖v‖
  have he := Real.exp_pos (2*δ)
  constructor
  · refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left h₃ (Real.exp_pos _).le).trans h₁)
    rw [prefixConstant,mul_inv,Real.exp_neg]
    ring
  · refine h₂.trans ((mul_le_mul_of_nonneg_left h₄ he.le).trans ?_)
    rw [prefixConstant]
    nlinarith only [mul_nonneg he.le hv]

/-- The metrics in the labels are a path of leaf metrics. -/
theorem prefix_metrics {δ : ℝ} (hδ : 0 ≤ δ)
    (hD : distortion (label_product hT d hd) T ≤ ENNReal.ofReal δ) :
    LeafMetrics (G A₄ g F) 0 T (prefixConstant δ) where
  lt := hT
  smooth := Optical.Lapse.Framed.regular (Optical.Lapse.Labels.g_smooth
    (e := fun p => letI := tangent_finite A₄ p
      finBasisOfFinrankEq ℝ (TangentSpace A₄ p) ((tangent_finrank p).trans (by simp)))
    (label_product hT d hd))
  elliptic s hs x := {
    symm := ((label_product hT d hd).slice_metric hs).symm x
    one_le := one_le_prefixConstant hδ
    lower := fun v => (prefix_comparable hσ hT d hd hδ hD hs x v).1
    upper := fun v => (prefix_comparable hσ hT d hd hδ hD hs x v).2 }

variable (e : ∀ p : M, Basis (Fin 4) ℝ (TangentSpace A₄ p))
    (orthonormal : ∀ p, Observer.LorentzFrame (g p).toBilinForm (e p) 0)
    (first : ∀ p, e p 0 = normal A₄ g t p) (smooth : ∀ i, SmoothField A₄ (fun p => e p i))

/-- **Theorem** `st:a28-normal-graph:prefix`. The admissible pair `Z` has size below the threshold
of the setup, and d is a smooth normalized maximal development of the normalized datum of sign σ
over `[0,T]`. Its parametrization F is smooth up to the caps by uniqueness, and the frame e is
smooth and adapted. The number `Aε` is the size of the connection bounds and δ bounds the
distortion. The conclusions are the bounds of the datum in the labels x, the comparison of the
metrics with `Q = 2e^{2δ}`, the bounds for the derivatives of the metric and the lapse, the
characterization of the frame in the labels, and all conclusions of `st:fd039-1:closed-graph`. The
Coulomb condition for the frame and the conditions `1 ≤ A`, `0 ≤ ε` and `δ ≤ 1` are not used. -/
theorem normal_graph_prefix (hT₁ : T ≤ 1)
    (C : CollarCover (labelProduct hT d hd e orthonormal first smooth)) {A ε δ : ℝ}
    (hs : 2 * referenceSize Z ≤ ENNReal.ofReal ε) (hm : A * ε ≤ 1)
    (hb : (labelProduct hT d hd e orthonormal first smooth).ConnectionBounds (A * ε))
    (hδ : 0 ≤ δ)
    (hD : distortion (label_product hT d hd) T ≤ ENNReal.ofReal δ) :
    let P := label_product hT d hd
    let B := labelProduct hT d hd e orthonormal first smooth
    let Q := prefixConstant δ
    let b₀ := eLpNorm (classicalGradient (scaleH Z.g)) 2 volume
    let U := ⨆ s ∈ Icc 0 T, eLpNorm (classicalGradient (metricArray B s)) ⊤ volume
    let L := ⨆ s ∈ Icc 0 T, eLpNorm (classicalGradient (metricArray B s)) 3 volume
    ((∀ j, MemWeighted ⊤ j (-1/2) (fun x => scaleH Z.g x - eSym) ∧
        MemWeighted ⊤ j (-3/2) (scaleK σ Z.k)) ∧
      weightedSum 2 (-1/2) (fun x => scaleH Z.g x - eSym) + weightedSum 1 (-3/2) (scaleK σ Z.k) ≤
        2 * referenceSize Z ∧
      b₀ = ENNReal.ofReal ((4:ℝ)^(-1/2 : ℝ)) * eLpNorm (classicalGradient Z.g) 2 volume ∧
      b₀ ≤ ENNReal.ofReal ε) ∧
    (∀ s ∈ Icc 0 T, Comparable (G A₄ g F s) Q) ∧
    (U < ⊤ ∧
      ⨆ s ∈ Icc 0 T, eLpNorm (classicalGradient (metricArray B s)) 2 volume ≤
        ENNReal.ofReal (transportConstant Q) * (b₀ + ENNReal.ofReal (A * ε)) ∧
      L ≤ ENNReal.ofReal (transportConstant Q ^ (2/3:ℝ)) *
        (b₀ + ENNReal.ofReal (A * ε)) ^ (2/3:ℝ) * U ^ (1/3:ℝ) ∧
      ⨆ s : interval hT, eLpNorm ((P.slice_metric s.property).differentialNorm (n A₄ g t F s)) 3
        (volumeMeasure (P.slice_metric s.property)) ≤
          ENNReal.ofReal (sixConstant Q ^ (1/2:ℝ) * (A * ε))) ∧
    (∀ s ∈ Icc 0 T, ∀ (x : X) (i : Fin 3) (v : X),
      mfderiv S₃ A₄ (leaf F s) x v = e (F (s,x)) i.succ ↔ v = labelFrame B s x i) ∧
    ∃ h : LeafMetrics (G A₄ g F) 0 T Q, L < ⊤ ∧ ∀ (𝕜 : Type) [RCLike 𝕜] (η : Ioc (0:ℝ) 1),
      (∀ s : Icc 0 T, CapRealization 𝕜 η Q L.toReal (leafMetric h s)) ∧
        HessianPaths 𝕜 η h (labelFrame B) := by
  intro P B Q b₀ U L
  have hQ : 1 ≤ Q := one_le_prefixConstant hδ
  obtain ⟨h₁,h₂,h₃,h₄⟩ := normalized_sizes Z hσ
  have hb₀ : b₀ ≤ ENNReal.ofReal ε := h₄.trans hs
  have hc : ∀ s ∈ Icc 0 T, Comparable (G A₄ g F s) Q := fun s hs =>
    prefix_comparable hσ hT d hd hδ hD hs
  have h : LeafMetrics (G A₄ g F) 0 T Q := prefix_metrics hσ hT d hd hδ hD
  let Sl := developmentSlab hT d hd e orthonormal first smooth
  have hn (s : Sl.J) (x : X) : n A₄ g t F s x ≤ 1 :=
    (C.lapse_mem (z := (s.val,x)) ⟨s.property,mem_univ x⟩).2
  -- the three arrangements of the derivatives of the metric
  have hd₁ (s : ℝ) (hs : s ∈ Icc 0 T) (x : X) :=
    cartesian_gradient_norm ((Restart.Completed.slice_smooth h.smooth hs).differentiable
      (by simp) x)
  have e₁ (q : ℝ≥0∞) (s : ℝ) (hs : s ∈ Icc 0 T) :
      eLpNorm (fun x => arr₃ (fderiv ℝ (G A₄ g F s) x)) q volume =
        eLpNorm (classicalGradient (metricArray B s)) q volume :=
    eLpNorm_congr_norm_ae (.of_forall fun x => (hd₁ s hs x).1.symm)
  have e₂ (q : ℝ≥0∞) (s : ℝ) (hs : s ∈ Icc 0 T) :
      eLpNorm (fun x => formArray (metricGradient (G A₄ g F s) x)) q volume =
        eLpNorm (classicalGradient (metricArray B s)) q volume :=
    eLpNorm_congr_norm_ae (.of_forall fun x => (hd₁ s hs x).2.symm)
  have hT₀ : (0:ℝ) ∈ Icc 0 T := left_mem_Icc.mpr hT.le
  have e₃ : eLpNorm (fun x => formArray (metricGradient (G A₄ g F 0) x)) 2 volume = b₀ := by
    rw [e₂ 2 0 hT₀]
    refine eLpNorm_congr_norm_ae (.of_forall fun x => ?_)
    have hs : ContDiff ℝ ∞ (scaleH Z.g) :=
      Z.fields.g_smooth.comp (contDiff_const_smul (4:ℝ))
    rw [← symmetric_gradient hs,← prefix_initial hσ hT d]
    rfl
  obtain ⟨k₁,k₂⟩ := graph_transport Sl P hT₁ hQ (fun s => hc s s.property) hn hm hb
  have k₃ : ⨆ s ∈ Icc 0 T, eLpNorm (classicalGradient (metricArray B s)) 2 volume ≤
      ENNReal.ofReal (transportConstant Q) * (b₀ + ENNReal.ofReal (A * ε)) := by
    rw [← e₃]
    exact (iSup_congr fun s => iSup_congr fun hs => (e₂ 2 s hs).symm).trans_le k₂
  let R := ENNReal.ofReal (transportConstant Q) * (b₀ + ENNReal.ofReal (A * ε))
  have hR : R < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.add_lt_top.mpr ⟨hb₀.trans_lt ENNReal.ofReal_lt_top,ENNReal.ofReal_lt_top⟩)
  obtain ⟨hU,hL⟩ := C.gradient_bounds (B₂ := R.toReal) fun s hs => by
    rw [ENNReal.ofReal_toReal hR.ne]
    exact (le_iSup₂ (f := fun s (_ : s ∈ Icc 0 T) =>
      eLpNorm (classicalGradient (metricArray B s)) 2 volume) s hs).trans k₃
  rw [ENNReal.ofReal_toReal hR.ne] at hL
  have hL' : L < ⊤ := hL.trans_lt (ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hR.ne)
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hU.ne))
  have hslope : slopeSup (G A₄ g F) T = L := iSup_congr fun s => iSup_congr fun hs => e₁ 3 s hs
  refine ⟨⟨h₁,h₂,h₃,hb₀⟩,hc,⟨hU,k₃,?_,?_⟩,fun s hs x i v => ?_,h,hL',fun 𝕜 _ η => ⟨fun s => ?_,?_⟩⟩
  · refine hL.trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2/3),
      ENNReal.ofReal_rpow_of_nonneg (transport_pos hQ).le (by norm_num)]
  · exact iSup_le fun s => (lapse_norm_leaf Sl P 3 s).symm.trans_le ((le_iSup (fun s : Sl.J =>
      eLpNorm ((Sl.riemannian s).differentialNorm fun z : Sl.Leaf s => Sl.n z.val) 3 (Sl.μ s))
        s).trans k₁)
  · have hz : (s,x) ∈ Lapse.slab T := ⟨hs,mem_univ x⟩
    obtain ⟨p₁,p₂,-,-,-,-,-,-,-,p₃,-,-⟩ := collar_basis hT d hd e orthonormal first smooth hz
    have hq : mfderiv S₃ A₄ (leaf F s) x (labelFrame B s x i) = e (F (s,x)) i.succ := by
      refine (p₁ _).symm.trans (.trans ?_ (p₃ i.succ))
      rw [labelFrame_eq B hz i]
    exact ⟨fun h => p₂ (h.trans hq.symm),fun h => h ▸ hq⟩
  · have := closed_graph_spaces h (hslope ▸ hL') 𝕜 η s
    rw [hslope] at this
    exact this
  · intro s b hs hsb hb u
    exact closed_graph_path h (hslope ▸ hL') (labelFrame_leaf B) hs hsb hb u

end Development

end Curvature.Strategy.NormalGraph
