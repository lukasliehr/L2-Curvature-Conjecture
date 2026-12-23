import Curvature.Optical.PhaseContinuation.Result
import Curvature.Terminal.FramedProducts
import Curvature.Terminal.OpticalData
import Curvature.Terminal.ReferenceBuffer.InitialChart

/-!
# The two signed phases on a framed product

Step 2 of the proof of Theorem `st:a20-reference-buffer:main`, phase part. The coefficients of a
record satisfy the hypotheses of Lemma `st:fd198-2:optical-data`, with the suprema of the first two
ordered spatial derivatives as bounds. The two signed phases of the optical theorem on `[0,T]`
restrict to a pair of phases on every framed product over `[0,S]`, `S ≤ T`, with the same lapse and
the same metric, and the chart comparison has the same constant.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.Frobenius
open scoped Curvature.Coulomb
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Terminal.ReferenceBuffer

open Angular (Sphere)
open Bel (ChartPoint)
open Harmonic (X)
open Optical (NormalBounds NormalData)
open Optical.Lapse (Framed slab)
open Optical.NormalData (Diffeomorphic Family Sign SignedCharts bilinear Ψ)
open Sobolev (axis)
open Strategy.Provisional (PhasePair)

section Transfer

variable {N : NormalBounds} {D : NormalData N} {S T C : ℝ}

/-- A signed phase on `[0,T]` is a signed phase on `[0,S]`, `0 < S ≤ T`. -/
theorem phase_shorter {σ : Sign} {u : Family} (hu : D.Phase σ (Icc 0 T) u) (h₀ : 0 < S)
    (hS : S ≤ T) : D.Phase σ (Icc 0 S) u where
  window := ⟨S,h₀,(hu.window.subset ⟨h₀.le,hS⟩).2,.inl rfl⟩
  smooth χ hχ t ht x hx := by
    obtain ⟨U,k,ho,hU,hk,he⟩ := hu.smooth χ hχ t ⟨ht.1,ht.2.trans hS⟩ x hx
    exact ⟨U,k,ho,hU,hk,he.filter_mono
      (nhdsWithin_mono _ (prod_mono (Icc_subset_Icc_right hS) Subset.rfl))⟩
  initial := hu.initial
  equation t ht x w := (hu.equation t ⟨ht.1,ht.2.trans hS⟩ x w).mono (Icc_subset_Icc_right hS)

variable {u : Sign → Family} (h : D.SignedCharts T C u) (hS : S ≤ T) (B : Framed S)
    (hn : ∀ z ∈ slab S, B.n z = D.n z)
    (hg : ∀ z ∈ slab S, ∀ v w, B.g z v w = bilinear (D.g z) v w)
include h hS hg

/-- The slice gradients of a phase for the two forms of the metric agree. -/
theorem phase_gradient (σ : Sign) {z : ChartPoint} (hz : z ∈ slab S) (θ : Sphere) :
    B.product.grad z (fun q => u σ (q.1,q.2,θ)) = D.grad (u σ) z.1 z.2 θ := by
  have hw := (h.phase σ).window
  have hz' : z.1 ∈ Icc 0 T := ⟨hz.1.1,hz.1.2.trans hS⟩
  have h₁ (v : X) : B.g z (B.product.grad z fun q => u σ (q.1,q.2,θ)) v =
      B.g z (D.grad (u σ) z.1 z.2 θ) v := by
    refine (B.product.grad_pair hz.1 _ v).trans ?_
    rw [B.symmetric z hz,hg z hz,D.gradient_dual hw hz']
    change (mfderiv 𝓘(ℝ,X) 𝓘(ℝ,ℝ) (fun x => u σ (z.1,x,θ)) z.2 : X →L[ℝ] ℝ) v = _
    rw [mfderiv_eq_fderiv]
    rfl
  have h₂ (v : X) : B.g z ((B.product.grad z fun q => u σ (q.1,q.2,θ)) -
      D.grad (u σ) z.1 z.2 θ) v = 0 := by
    rw [map_sub]
    exact sub_eq_zero.mpr (h₁ v)
  by_contra hne
  exact ((B.positive hz _ (sub_ne_zero.mpr hne)).trans_eq (h₂ _)).false

include hn in
/-- The two phases on `[0,S]` as a pair of signed phases of the framed product. -/
def phasesOf : PhasePair B where
  u := u
  smooth σ := (phase_shorter (h.phase σ) B.length hS).smooth
  equation σ p hp θ := by
    have hz : p ∈ slab S := ⟨hp,mem_univ _⟩
    have h₁ := (D.phase_iff_normal.mp (phase_shorter (h.phase σ) B.length hS)).2.2.2 p.1 hp p.2 θ
    rw [phase_gradient h hS B hg σ hz θ]
    change (B.n p)⁻¹ * derivWithin (fun s => u σ (s,p.2,θ)) (Icc 0 S) p.1 =
      -σ.val * √(B.g p (D.grad (u σ) p.1 p.2 θ) (D.grad (u σ) p.1 p.2 θ))
    rw [hn p hz,hg p hz]
    exact h₁
  regular σ p hp θ := h.gradient σ p.1 ⟨hp.1,hp.2.trans hS⟩ p.2 θ

/-- The chart comparison of the pair, with the constant of the optical theorem. -/
theorem phasesOf_comparison : ChartComparison (phasesOf h hS B hn hg) C where
  one_le := (h.comparison Optical.NormalData.plus).1
  diffeomorphic σ t ht w := h.diffeomorphic σ t ⟨ht.1,ht.2.trans hS⟩ w
  compared σ t ht w x v := by
    rw [hg (t,x) ⟨ht,mem_univ _⟩]
    exact (h.comparison σ).2 t ⟨ht.1,ht.2.trans hS⟩ w x v

/-- The phases start at the given signed seed. -/
theorem phasesOf_initial (σ : Sign) (x : X) (θ : Sphere) :
    (phasesOf h hS B hn hg).u σ (0,x,θ) = Optical.NormalData.signed D.a σ (x,θ) :=
  congrFun (h.phase σ).initial (x,θ)

end Transfer

section Coefficients

open Coulomb.Window (BoundedPath)
open Extension.Radial (partial₁ partial₂)
open Temporal (Leaf)

/-- The first two ordered spatial derivatives of a path in `C_b²` are bounded on a compact
interval of times. -/
theorem partial_bounds {a b : ℝ} (hab : a ≤ b) {f : ℝ → X → ℝ} (h : BoundedPath a b ⊤ 2 f) :
    ∃ K : ℝ, ∀ t ∈ Icc a b, ∀ x, (∀ i, partial₁ i (f t) x ^ 2 ≤ K) ∧
      ∀ i j, partial₂ i j (f t) x ^ 2 ≤ K := by
  have key {q : ℕ} {F : ℝ → X → ℝ} (hF : BoundedPath a b ⊤ q F) :
      ∃ K : ℝ, ∀ t ∈ Icc a b, ∀ x, F t x ^ 2 ≤ K := by
    obtain ⟨K,-,hK⟩ := (hF.mono (Nat.zero_le q)).uniform hab
    refine ⟨K ^ 2,fun t ht x => ?_⟩
    have h₁ := hK ⟨0,Weighted.mem_indices.mpr (by simp)⟩ t ht x
    change ‖Mixed.derivs axis 0 (F t) x‖ ≤ K at h₁
    rw [Mixed.derivs_zero,Real.norm_eq_abs] at h₁
    exact sq_le_sq' (abs_le.mp h₁).1 (abs_le.mp h₁).2
  have h₁ (i : Fin 3) : BoundedPath a b ⊤ 1 fun t x => partial₁ i (f t) x := h.partial i
  have h₂ (i j : Fin 3) : BoundedPath a b ⊤ 0 fun t x => partial₂ i j (f t) x :=
    (h₁ j).partial i
  choose K₁ hK₁ using fun i => key (h₁ i)
  choose K₂ hK₂ using fun ij : Fin 3 × Fin 3 => key (h₂ ij.1 ij.2)
  have p₁ (i : Fin 3) : K₁ i ≤ ∑ i, |K₁ i| := (le_abs_self _).trans
    (Finset.single_le_sum (f := fun i => |K₁ i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
  have p₂ (ij : Fin 3 × Fin 3) : K₂ ij ≤ ∑ i, |K₂ i| := (le_abs_self _).trans
    (Finset.single_le_sum (f := fun i => |K₂ i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ ij))
  have q₁ : 0 ≤ ∑ i, |K₁ i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have q₂ : 0 ≤ ∑ i, |K₂ i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨∑ i, |K₁ i| + ∑ i, |K₂ i|,fun t ht x => ⟨fun i => ?_,fun i j => ?_⟩⟩
  · exact (hK₁ i t ht x).trans ((p₁ i).trans (le_add_of_nonneg_right q₂))
  · exact (hK₂ (i,j) t ht x).trans ((p₂ (i,j)).trans (le_add_of_nonneg_left q₁))

universe v

variable {D : MaximalData.{v}} {Λ₀ : ℝ} {C : InitialCoordinates D Λ₀} {E L M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace L]
    [TopologicalSpace M] [ChartedSpace L M] {I : ModelWithCorners ℝ E L} [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    {J : Time.Forward} {h : BilinearField I M} {t : M → ℝ} {ι : D.M → M} {F : ℝ × D.M → M}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold 𝓘(ℝ,X) ∞ (Leaf J.toDomain t s)]
    {d : Development D I J h t ι F} {a : ℝ} {c : WindowConstants}

/-- **The optical coefficients of a record.** The metric and the lapse of a coefficient record on
`[0,a]` satisfy the hypotheses of Lemma `st:fd198-2:optical-data`. The bounds of the first two
ordered derivatives are finite by the paths in `C_b²`. -/
theorem record_coefficients (W : CoefficientWindow C d 0 a c) :
    ∃ B₁ B₂ : ℝ, SlabCoefficients a c.ν c.Λ B₁ B₂
      (fun z => components (LowReference.chartMetric d C.x z.1) z.2)
      fun z => LowReference.chartLapse I h t F C.x z.1 z.2 := by
  have hm (i j : Fin 3) : BoundedPath 0 a ⊤ 2 fun s x =>
      components (LowReference.chartMetric d C.x s) x i j :=
    (W.bounded_metric 2).linear
      (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ i j))
  choose K hK using fun i j => partial_bounds W.lt.le (hm i j)
  obtain ⟨K',hK'⟩ := partial_bounds W.lt.le (W.bounded_lapse 2)
  have hn : W.slab.n = fun z => LowReference.chartLapse I h t F C.x z.1 z.2 :=
    funext fun z => (W.slab_fields z).1
  have hg : W.slab.h = fun z => LowReference.chartMetric d C.x z.1 z.2 :=
    funext fun z => (W.slab_fields z).2
  refine ⟨√(∑ _i : Fin 3, ∑ i, ∑ j, K i j) + √(∑ _i : Fin 3, K'),
    √(∑ _i : Fin 3, ∑ _j : Fin 3, ∑ i, ∑ j, K i j) + √(∑ _i : Fin 3, ∑ _j : Fin 3, K'),?_⟩
  have hs : Optical.Slab.Smooth (Icc 0 a) W.slab.h := W.slab.smooth_h
  have hs' : Optical.Slab.Smooth (Icc 0 a) W.slab.n := W.slab.smooth_n
  rw [hg] at hs
  rw [hn] at hs'
  refine ⟨W.lt,c.lower,c.one_le,fun i j => ?_,hs',fun s hs x => ?_,fun s hs x v => ?_,W.lapse,
    fun s hs x => ?_,fun s hs x => ?_,fun s hs x => ?_,fun s hs x => ?_⟩
  · exact Coulomb.slab_comp hs (a := fun G : X →L[ℝ] X →L[ℝ] ℝ => G (axis i) (axis j))
      ((contDiff_id.clm_apply contDiff_const).clm_apply contDiff_const)
  · refine Matrix.IsSymm.ext fun i j => ?_
    have h₁ := W.slab.h_symm (p := (s,x)) ⟨hs,mem_univ _⟩ (axis j) (axis i)
    rw [hg] at h₁
    exact h₁
  · have h₁ := W.comparable s hs x v
    rw [← matrix_components,CoordinateDensity.quadratic]
    exact h₁
  · exact (Real.sqrt_le_sqrt (Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun i _ =>
      Finset.sum_le_sum fun j _ => (hK i j s hs x).1 k)).trans
        (le_add_of_nonneg_right (Real.sqrt_nonneg _))
  · exact (Real.sqrt_le_sqrt (Finset.sum_le_sum fun k _ => (hK' s hs x).1 k)).trans
      (le_add_of_nonneg_left (Real.sqrt_nonneg _))
  · exact (Real.sqrt_le_sqrt (Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ =>
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (hK i j s hs x).2 k l)).trans
        (le_add_of_nonneg_right (Real.sqrt_nonneg _))
  · exact (Real.sqrt_le_sqrt (Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ =>
      (hK' s hs x).2 k l)).trans (le_add_of_nonneg_left (Real.sqrt_nonneg _))

/-- A bilinear form on `ℝ³` in its entries. -/
theorem form_entries (G : X →L[ℝ] X →L[ℝ] ℝ) (v w : X) :
    G v w = ∑ i, v i * ∑ j, G (axis i) (axis j) * w j := by
  conv_lhs => rw [← Sobolev.sum_coord_axis v,← Sobolev.sum_coord_axis w]
  simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- The bilinear form of the component matrix is the form itself. -/
theorem components_bilinear (B : BilinearField 𝓘(ℝ,X) X) (x v w : X) :
    bilinear (components B x) v w = B x v w := by
  rw [Optical.NormalData.bilinear_eq]
  exact (form_entries (B x) v w).symm

end Coefficients

section Input

open Initial.Annulus (Parameters)
open Temporal (Leaf)

variable {c₀ : Extension.Classical.Choices} {A : Extension.Classical.Setup c₀} {q : Parameters A}
    {P : InputChoices q} (D : PreparedInput P) {E L M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace L]
    [TopologicalSpace M] [ChartedSpace L M] {I : ModelWithCorners ℝ E L} [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    {J : Time.Forward} {h : BilinearField I M} {t : M → ℝ} {ι : X → M} {F : ℝ × X → M}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold 𝓘(ℝ,X) ∞ (Leaf J.toDomain t s)]
    {d : Development D.space.datum I J h t ι F} {a : ℝ} {c : WindowConstants}

/-- **The phases of a prepared input on a record.** For a coefficient record on `[0,a]` there are
`T₀ ∈ (0,a)` and `C ≥ 1` such that every framed product over `[0,S]`, `S ≤ T₀`, with the lapse and
the metric of the record has two signed phases that start at `p_σ`, with the chart comparison C. -/
theorem record_phases (W : CoefficientWindow D.coordinates d 0 a c) :
    ∃ T₀ ∈ Ioo 0 a, ∃ C : ℝ, 1 ≤ C ∧ ∀ (S : ℝ) (B : Framed S), S ≤ T₀ →
      (∀ z ∈ slab S, B.n z = LowReference.chartLapse I h t F D.coordinates.x z.1 z.2) →
      (∀ z ∈ slab S, B.g z = LowReference.chartMetric d D.coordinates.x z.1 z.2) →
      ∃ Q : PhasePair B, ChartComparison Q C ∧ ∀ σ x θ, Q.u σ (0,x,θ) = D.phase σ (x,θ) := by
  obtain ⟨B₁,B₂,hc⟩ := record_coefficients W
  obtain ⟨⟨T₀,hT,C,hC,hu⟩,-⟩ :=
    Optical.NormalData.signed_continuation (D.normalBounds hc)
  refine ⟨T₀,hT,C,hC,fun S B hS hn hg => ?_⟩
  obtain ⟨u,hu⟩ := hu (D.normalData hc)
  have hg' : ∀ z ∈ slab S, ∀ v w, B.g z v w = bilinear ((D.normalData hc).g z) v w := by
    intro z hz v w
    rw [hg z hz]
    exact (components_bilinear _ z.2 v w).symm
  refine ⟨phasesOf hu hS B hn hg',phasesOf_comparison hu hS B hn hg',fun σ x θ => ?_⟩
  refine (phasesOf_initial hu hS B hn hg' σ x θ).trans ?_
  change Optical.NormalData.signed (Optical.NormalData.signed _ Optical.NormalData.plus) σ _ = _
  rw [Optical.NormalData.signed_plus]
  rfl

end Input

end Curvature.Terminal.ReferenceBuffer
