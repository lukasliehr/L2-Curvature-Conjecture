import Curvature.Optical.PhaseSlab.Calculus.Metric

/-!
# The wave operator on a closed slab

The wave operator of `st:fm064-1:slab-calculus` for real and complex functions of class `C²`. In
a product chart it is `Σ g^{ab}(∂_a∂_b v - Σ Γ^c_{ab} ∂_c v)`, with the Christoffel coefficients
of the coordinate formula and derivatives within the slab. The covariant Hessian is a bilinear
form which transforms with the differential of the transition. Hence its trace does not depend on
the chart, also at the caps.
-/

open Filter Set Module Manifold IsManifold
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Optical.SlabCalculus

open AngularGeometry AngularGeometry.NormalSlab
open Chart (Form Lin gram gram_apply)
open ClosedData (coords)
open NormalFoliation.OrientedVolume (timeFirst)
open Slab (side coord change)

variable {J : Time.Domain} {E M F F' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup F'] [NormedSpace ℝ F']

local notation "𝓢" => 𝓘(ℝ,E)

/-- The first two derivatives within a set are local. -/
theorem local_two {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {K U : Set X} (hU : IsOpen U) {z : X} (hz : z ∈ K ∩ U) (f : X → Y) :
    fderivWithin ℝ f (K ∩ U) z = fderivWithin ℝ f K z ∧
      fderivWithin ℝ (fderivWithin ℝ f (K ∩ U)) (K ∩ U) z =
        fderivWithin ℝ (fderivWithin ℝ f K) K z := by
  have h {w : X} (hw : w ∈ K ∩ U) : fderivWithin ℝ f (K ∩ U) w = fderivWithin ℝ f K w :=
    fderivWithin_inter (hU.mem_nhds hw.2)
  exact ⟨h hz,(fderivWithin_congr (fun w hw => h hw) (h hz)).trans
    (fderivWithin_inter (hU.mem_nhds hz.2))⟩

namespace SlabMetric

variable (g : SlabMetric J E M) (u : Basis (Fin 3) ℝ E) {χ ξ : OpenPartialHomeomorph M E}
    {p : ℝ × M} {z : ℝ × E} {v w : ℝ × M → F}

/-- The matrix `(g_ab)` of the metric in the basis `C_χ⁻¹e_a`. -/
def matrix (χ : OpenPartialHomeomorph M E) (z : ℝ × E) : Matrix (Fin 4) (Fin 4) ℝ :=
  gram (g.inChart χ z) (timeFirst u)

/-- The Christoffel coefficients `Γ^c_{ab} = ½ Σ g^{cl}(∂_a g_{bl} + ∂_b g_{al} - ∂_l g_{ab})`,
with derivatives within the slab. -/
def christoffel (χ : OpenPartialHomeomorph M E) (c a b : Fin 4) (z : ℝ × E) : ℝ :=
  let D (i j k : Fin 4) : ℝ :=
    fderivWithin ℝ (fun y => g.matrix u χ y j k) (region J χ) z (timeFirst u i)
  1/2 * ∑ l, (g.matrix u χ z)⁻¹ c l * (D a b l + D b a l - D l a b)

/-- The wave operator `Σ g^{ab}(∂_a∂_b v - Σ Γ^c_{ab} ∂_c v)` in a product chart. -/
def waveIn (χ : OpenPartialHomeomorph M E) (v : ℝ × M → F) (z : ℝ × E) : F :=
  ∑ a, ∑ b, (g.matrix u χ z)⁻¹ a b • (second J χ v z (timeFirst u a) (timeFirst u b) -
    ∑ c, g.christoffel u χ c a b z • first J χ v z (timeFirst u c))

/-- The wave operator `□v` on the slab. -/
def wave (v : ℝ × M → F) (p : ℝ × M) : F :=
  g.waveIn u (chartAt E p.2) v (coords (chartAt E p.2) p)

/-- The connection coefficients as a bilinear map. -/
def connection (χ : OpenPartialHomeomorph M E) (z : ℝ × E) :
    Lin (ℝ × E) (Lin (ℝ × E) (ℝ × E)) :=
  (ContinuousLinearMap.compL ℝ (ℝ × E) (Lin (ℝ × E) ℝ) (ℝ × E) (g.inChart χ z).inverse).comp
    (Chart.koszul (fderivWithin ℝ (g.inChart χ) (side J.carrier E) z))

/-- The covariant Hessian `∂_X∂_Y v - Γ(X,Y)v`. -/
def hessian (χ : OpenPartialHomeomorph M E) (v : ℝ × M → F) (z : ℝ × E) :
    (ℝ × E) →L[ℝ] (ℝ × E) →L[ℝ] F :=
  second J χ v z -
    (ContinuousLinearMap.compL ℝ (ℝ × E) (ℝ × E) F (first J χ v z)).comp (g.connection χ z)

theorem hessian_apply (X Y : ℝ × E) : g.hessian χ v z X Y =
    second J χ v z X Y - first J χ v z (g.connection χ z X Y) := rfl

variable [FiniteDimensional ℝ E]

theorem chart_Γ (hχ : χ ∈ maximalAtlas 𝓢 ∞ M) (z : ℝ × E) :
    (g.chart hχ).Γ z = g.connection χ z := rfl

/-- The coordinate formula gives the coefficients of the connection. -/
theorem christoffel_eq (hχ : χ ∈ maximalAtlas 𝓢 ∞ M) (hz : z ∈ region J χ) (c a b : Fin 4) :
    g.christoffel u χ c a b z =
      (timeFirst u).repr (g.connection χ z (timeFirst u a) (timeFirst u b)) c := by
  have hd (i j k : Fin 4) : fderivWithin ℝ (fun y => g.matrix u χ y j k) (region J χ) z
      (timeFirst u i) = fderivWithin ℝ (g.inChart χ) (side J.carrier E) z (timeFirst u i)
        (timeFirst u j) (timeFirst u k) := by
    have h := (((g.inChart_smooth hχ).differentiableOn (by simp) z hz).hasFDerivWithinAt.clm_apply
      (hasFDerivWithinAt_const (timeFirst u j) z (region J χ))).clm_apply
        (hasFDerivWithinAt_const (timeFirst u k) z (region J χ))
    have he : (fun y => g.matrix u χ y j k) = fun y => g.inChart χ y (timeFirst u j)
        (timeFirst u k) := funext fun y => gram_apply _ _ _ _
    rw [he,h.fderivWithin (region_unique z hz),← fderivWithin_region hz]
    simp
  change _ = (timeFirst u).repr ((g.inChart χ z).inverse (Chart.koszul _ _ _)) c
  rw [repr_inverse (g.inChart_invertible hχ hz) (g.inChart_symm hχ hz),christoffel]
  simp only [hd,Chart.koszul_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [matrix]
  ring

/-- The wave operator is the metric trace of the covariant Hessian. -/
theorem waveIn_eq (hχ : χ ∈ maximalAtlas 𝓢 ∞ M) (hz : z ∈ region J χ) (v : ℝ × M → F) :
    g.waveIn u χ v z = metricTrace (g.inChart χ z) (timeFirst u) (g.hessian χ v z) := by
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  refine congrArg _ ?_
  rw [hessian_apply]
  refine congrArg _ ?_
  conv_rhs => rw [← (timeFirst u).sum_repr (g.connection χ z (timeFirst u a) (timeFirst u b))]
  rw [map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_smul,g.christoffel_eq u hχ hz]

/-- The covariant Hessian of a `C²` function transforms with the differential of the transition,
since the second derivatives of the transition cancel. -/
theorem hessian_change (hχ : χ ∈ maximalAtlas 𝓢 ∞ M) (hξ : ξ ∈ maximalAtlas 𝓢 ∞ M)
    (hv : Regular E J 2 v) (hp : p.1 ∈ J.carrier) (hx : p.2 ∈ χ.source) (hy : p.2 ∈ ξ.source)
    (X Y : ℝ × E) : g.hessian ξ v (coords ξ p) X Y = g.hessian χ v (coords χ p)
      (chartFrame hχ hx ((chartFrame hξ hy).symm X))
      (chartFrame hχ hx ((chartFrame hξ hy).symm Y)) := by
  let φ : ℝ × E → ℝ × E := change ξ χ
  let W : Set (ℝ × E) := univ ×ˢ (ξ.target ∩ ξ.symm ⁻¹' χ.source)
  have hW : IsOpen W := isOpen_univ.prod (ξ.isOpen_inter_preimage_symm χ.open_source)
  have hq : coords ξ p ∈ W := ⟨mem_univ _,Slab.overlap hy hx⟩
  have hK : region J ξ ∩ W = side J.carrier E ∩ W := by
    rw [region_eq,inter_assoc,inter_eq_right.mpr (show W ⊆ univ ×ˢ ξ.target from
      prod_mono Subset.rfl inter_subset_left)]
  have hzS : coords ξ p ∈ side J.carrier E ∩ W := ⟨⟨hp,mem_univ _⟩,hq⟩
  have hzK : coords ξ p ∈ region J ξ ∩ W := hK ▸ hzS
  have hφ : φ (coords ξ p) = coords χ p := Slab.change_at hy p.1 χ
  have hm : MapsTo φ (region J ξ ∩ W) (region J χ) := fun w hw =>
    ⟨hw.1.1,χ.map_source hw.2.2.2⟩
  have hs : ContDiffOn ℝ 2 φ (region J ξ ∩ W) :=
    ((Slab.change_smooth hξ hχ).mono inter_subset_right).of_le
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
  have hf : EqOn (coord ξ v) (coord χ v ∘ φ) (region J ξ ∩ W) := fun w hw =>
    congrArg (fun x => v (w.1,x)) (χ.left_inv hw.2.2.2).symm
  have hu := region_unique (J := J) (χ := ξ) |>.inter hW
  have h₂ := second_comp hu region_unique hs (hv χ hχ) hm hzK X Y
  have h₁ : fderivWithin ℝ (coord χ v ∘ φ) (region J ξ ∩ W) (coords ξ p) =
      (first J χ v (φ (coords ξ p))).comp (fderivWithin ℝ φ (region J ξ ∩ W) (coords ξ p)) :=
    fderivWithin_comp _ ((hv.two hχ).1 _ (hm hzK))
      (hs.differentiableOn (by simp) _ hzK) hm (hu _ hzK)
  have hl := local_two hW hzK (coord ξ v)
  have hl' := local_two hW hzS φ
  have he : EqOn (fderivWithin ℝ (coord ξ v) (region J ξ ∩ W))
      (fderivWithin ℝ (coord χ v ∘ φ) (region J ξ ∩ W)) (region J ξ ∩ W) := fun w hw =>
    fderivWithin_congr hf (hf hw)
  rw [← fderivWithin_congr he (he hzK),hl.2,hK,hl'.1,hl'.2,hφ] at h₂
  rw [← he hzK,hl.1,hK,hl'.1,hφ] at h₁
  have hΓ := (g.transition hχ hξ).Γ_eq hzS (mem_univ (0:ℝ)) X Y
  change fderivWithin ℝ φ (side J.carrier E) (coords ξ p) (g.connection ξ (coords ξ p) X Y) =
    g.connection χ (φ (coords ξ p)) (fderivWithin ℝ φ (side J.carrier E) (coords ξ p) X)
      (fderivWithin ℝ φ (side J.carrier E) (coords ξ p) Y) +
      fderivWithin ℝ (fderivWithin ℝ φ (side J.carrier E)) (side J.carrier E) (coords ξ p) X Y at hΓ
  have hA (X : ℝ × E) := transition_deriv hχ hξ hp hx hy X
  change ∀ X, fderivWithin ℝ φ (side J.carrier E) (coords ξ p) X = _ at hA
  rw [hφ] at hΓ
  rw [hessian_apply,hessian_apply,← hA,← hA]
  change fderivWithin ℝ (fderivWithin ℝ (coord ξ v) (region J ξ)) (region J ξ) (coords ξ p) X Y -
    fderivWithin ℝ (coord ξ v) (region J ξ) (coords ξ p) _ = _
  rw [h₂,h₁,ContinuousLinearMap.comp_apply,hΓ,map_add]
  change second J χ v (coords χ p) _ _ + first J χ v (coords χ p) _ -
    (first J χ v (coords χ p) _ + first J χ v (coords χ p) _) = _
  abel

/-- The wave operator does not depend on the chart, on the whole closed slab. -/
theorem waveIn_change (hχ : χ ∈ maximalAtlas 𝓢 ∞ M) (hξ : ξ ∈ maximalAtlas 𝓢 ∞ M)
    (hv : Regular E J 2 v) (hp : p.1 ∈ J.carrier) (hx : p.2 ∈ χ.source) (hy : p.2 ∈ ξ.source) :
    g.waveIn u ξ v (coords ξ p) = g.waveIn u χ v (coords χ p) := by
  have hz : coords ξ p ∈ region J ξ := ⟨hp,ξ.map_source hy⟩
  have hz' : coords χ p ∈ region J χ := ⟨hp,χ.map_source hx⟩
  rw [g.waveIn_eq u hξ hz,g.waveIn_eq u hχ hz',
    metricTrace_map ((chartFrame hξ hy).symm.trans (chartFrame hχ hx)) (fun X Y => ?_)
      (g.hessian_change hχ hξ hv hp hx hy) (timeFirst u)]
  · exact metricTrace_basis (g.inChart_invertible hχ hz') (g.inChart_symm hχ hz') _ _ _
  · have h := g.inChart_frame hξ hy ((chartFrame hξ hy).symm X) ((chartFrame hξ hy).symm Y)
    rw [ContinuousLinearEquiv.apply_symm_apply,ContinuousLinearEquiv.apply_symm_apply] at h
    exact h.trans (g.inChart_frame hχ hx _ _).symm

variable [IsManifold 𝓘(ℝ,E) ∞ M]

/-- The wave operator in an arbitrary chart of the maximal atlas. -/
theorem wave_chart (hχ : χ ∈ maximalAtlas 𝓢 ∞ M) (hv : Regular E J 2 v) (hp : p.1 ∈ J.carrier)
    (hx : p.2 ∈ χ.source) : g.wave u v p = g.waveIn u χ v (coords χ p) :=
  g.waveIn_change u hχ (chart_mem_maximalAtlas p.2) hv hp hx (mem_chart_source E p.2)

/-- The wave operator does not depend on the basis of the model. -/
theorem wave_basis (u u' : Basis (Fin 3) ℝ E) (v : ℝ × M → F) (hp : p.1 ∈ J.carrier) :
    g.wave u v p = g.wave u' v p := by
  have hχ := chart_mem_maximalAtlas (I := 𝓘(ℝ,E)) (n := ∞) p.2
  have hz : coords (chartAt E p.2) p ∈ region J (chartAt E p.2) := ⟨hp,mem_chart_target E p.2⟩
  rw [wave,wave,g.waveIn_eq u hχ hz,g.waveIn_eq u' hχ hz]
  exact metricTrace_basis (g.inChart_invertible hχ hz) (g.inChart_symm hχ hz) _ _ _

/-- The wave operator commutes with real linear maps of the values, in particular with the real
and the imaginary part. -/
theorem wave_linear (P : F →L[ℝ] F') (hv : Regular E J 2 v) (hp : p.1 ∈ J.carrier) :
    g.wave u (fun q => P (v q)) p = P (g.wave u v p) := by
  have hχ := chart_mem_maximalAtlas (I := 𝓘(ℝ,E)) (n := ∞) p.2
  have hz : coords (chartAt E p.2) p ∈ region J (chartAt E p.2) := ⟨hp,mem_chart_target E p.2⟩
  rw [wave,wave,g.waveIn_eq u hχ hz,g.waveIn_eq u hχ hz]
  refine metricTrace_linear P _ _ _ fun X Y => ?_
  rw [hessian_apply,hessian_apply,(hv.linear P hχ hz X Y).2,(hv.linear P hχ hz _ Y).1,map_sub]

/-- For a complex function the real and imaginary parts are treated separately. -/
theorem wave_parts {v : ℝ × M → ℂ} (hv : Regular E J 2 v) (hp : p.1 ∈ J.carrier) :
    (g.wave u v p).re = g.wave u (fun q => (v q).re) p ∧
      (g.wave u v p).im = g.wave u (fun q => (v q).im) p :=
  ⟨(g.wave_linear u Complex.reCLM hv hp).symm,(g.wave_linear u Complex.imCLM hv hp).symm⟩

/-- The wave operator of a function of class `C^{m+2}` is of class `Cᵐ`, up to the caps. -/
theorem wave_regular {m : ℕ} (hv : Regular E J (m+2) v) : Regular E J m (g.wave u v) := by
  intro χ hχ
  letI := FiniteDimensional.complete ℝ E
  have h2 : Regular E J 2 v := hv.of_le (Nat.le_add_left 2 m)
  have h₁ : ContDiffOn ℝ (m+1) (first J χ v) (region J χ) :=
    (hv χ hχ).fderivWithin region_unique (by norm_cast)
  have h₂ : ContDiffOn ℝ m (second J χ v) (region J χ) := h₁.fderivWithin region_unique le_rfl
  have hK : (g.chart hχ).toPatch.K = region J χ := Set.ext fun z => mem_patchK
  have hm : ((m:ℕ∞ω)) ≤ ∞ := by exact_mod_cast le_top
  have hΓ : ContDiffOn ℝ m (g.connection χ) (region J χ) :=
    hK ▸ ((g.chart hχ).smooth_Γ).of_le hm
  have hi : ContDiffOn ℝ m (fun z => (g.inChart χ z).inverse) (region J χ) :=
    hK ▸ ((g.chart hχ).smooth_inverse).of_le hm
  have h₀ : ContDiffOn ℝ m (first J χ v) (region J χ) := h₁.of_le le_self_add
  have hs : ContDiffOn ℝ m (fun z => ∑ a, g.hessian χ v z (timeFirst u a)
      ((g.inChart χ z).inverse ((timeFirst u).coord a).toContinuousLinearMap)) (region J χ) := by
    simp only [hessian_apply]
    refine .sum fun a _ => ?_
    have hr : ContDiffOn ℝ m (fun z => (g.inChart χ z).inverse
      ((timeFirst u).coord a).toContinuousLinearMap) (region J χ) := hi.clm_apply contDiffOn_const
    exact ((h₂.clm_apply contDiffOn_const).clm_apply hr).sub
      (h₀.clm_apply ((hΓ.clm_apply contDiffOn_const).clm_apply hr))
  refine hs.congr fun z hz => ?_
  have hx := χ.map_target hz.2
  have hc : coords χ (z.1,χ.symm z.2) = z := Prod.ext rfl (χ.right_inv hz.2)
  have hw := g.wave_chart u (p := (z.1,χ.symm z.2)) hχ h2 hz.1 hx
  rw [hc,g.waveIn_eq u hχ hz,
    metricTrace_eq (g.inChart_invertible hχ hz) (g.inChart_symm hχ hz)] at hw
  exact hw

end SlabMetric

section Connection

variable [FiniteDimensional ℝ E] (g : SlabMetric J E M) {χ ξ : OpenPartialHomeomorph M E}
    {p : ℝ × M} {z : ℝ × E}

/-- The connection coefficients of two product charts differ by the second derivative of the
transition: `A^r_l Γ̃^l_{ab} = A^i_a A^j_b Γ^r_{ij} + W^r_{ab}`. -/
theorem SlabMetric.connection_change (hχ : χ ∈ maximalAtlas 𝓢 ∞ M) (hξ : ξ ∈ maximalAtlas 𝓢 ∞ M)
    (hp : p.1 ∈ J.carrier) (hx : p.2 ∈ χ.source) (hy : p.2 ∈ ξ.source) (X Y : ℝ × E) :
    let A := fderivWithin ℝ (change ξ χ) (side J.carrier E)
    A (coords ξ p) (g.connection ξ (coords ξ p) X Y) =
      g.connection χ (coords χ p) (A (coords ξ p) X) (A (coords ξ p) Y) +
        fderivWithin ℝ A (side J.carrier E) (coords ξ p) X Y := by
  have h := (g.transition hχ hξ).Γ_eq (z := coords ξ p) ⟨⟨hp,mem_univ _⟩,mem_univ _,
    Slab.overlap hy hx⟩ (mem_univ (0:ℝ)) X Y
  rw [show change ξ χ (coords ξ p) = coords χ p from Slab.change_at hy p.1 χ] at h
  exact h

/-- The connection has no torsion and is compatible with the metric. -/
theorem SlabMetric.connection_metric (hχ : χ ∈ maximalAtlas 𝓢 ∞ M) (hz : z ∈ region J χ)
    (X Y Z : ℝ × E) : g.connection χ z X Y = g.connection χ z Y X ∧
      fderivWithin ℝ (g.inChart χ) (region J χ) z X Y Z =
        g.inChart χ z (g.connection χ z X Y) Z + g.inChart χ z Y (g.connection χ z X Z) := by
  have hq : (z,(0:ℝ)) ∈ (g.chart hχ).R := ⟨mem_patchK.mpr hz,mem_univ _⟩
  refine ⟨(g.chart hχ).Γ_symm hq X Y,?_⟩
  rw [fderivWithin_region hz]
  exact (g.chart hχ).compatible_const hq X Y Z

end Connection
end Curvature.Optical.SlabCalculus
