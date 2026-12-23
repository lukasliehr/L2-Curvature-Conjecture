import Curvature.ProductSlab.Completed.CapGraph.Space

/-!
# Extension of a cap map from the common domain

Lemma `st:fb179-1:cap-graph`. A linear bijection Q of `X¹ = X⁰ ∩ Ẋ₁` onto the intersection of the
two completions, whose first estimates hold on one slice, has an inverse which is bounded for the
graph size `D_g` alone. The inverse extends to the completed graph space with values in `Ẋ₁`. The
extension is injective, since a pair with vanishing second derivatives and vanishing `dw` is zero.
Its range with the norm `‖λh‖₂ + θ‖dv‖_{L²(g)}` is the space `X_*`, and the inverse of the extension
is the cap map.
-/

open Filter MeasureTheory Module Set TopologicalSpace
open scoped Topology ENNReal
noncomputable section
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 200000

namespace Curvature.ProductSlab

open Angular (Space)
open Chart (Form)
open Restart.Completed
open FIO (X₁ value radius)
open FIO.Spectral (Weighted Core homogeneous weighted includeCore intersection_dense weighted_eq)

variable {g : Space → Form Space} {Λ L C : ℝ} {θ : Ioc (0:ℝ) 1}

/-- The factor `c_F = (2π)^{3/2}`. -/
def capFactor : ℝ := (2 * Real.pi) ^ (3/2:ℝ)

theorem capFactor_pos : 0 < capFactor := Real.rpow_pos_of_pos (by positivity) _

/-- The part in the completed graph space of an element of the intersection. -/
def interGraph (θ : Ioc (0:ℝ) 1) : Inter θ →ₗ[ℂ] Graph θ :=
  ((WithLp.sndL 1 ℂ Energy (Graph θ)).comp (interSpace θ).subtypeL).toLinearMap

theorem interGraph_dense (θ : Ioc (0:ℝ) 1) : DenseRange (interGraph θ) := by
  refine (graph_dense θ).mono ?_
  rintro _ ⟨z,rfl⟩
  exact ⟨interTest θ z,rfl⟩

/-- A bijection `Q : X¹ → E₀ ∩ E_*` as a map into the completed graph space. -/
def capMap (Q : X₁ ≃ₗ[ℂ] Inter θ) : X₁ →ₗ[ℂ] Graph θ := interGraph θ ∘ₗ Q.toLinearMap

theorem capMap_apply (Q : X₁ ≃ₗ[ℂ] Inter θ) (h : X₁) : capMap Q h = (Q h).1.snd := rfl

theorem capMap_dense (Q : X₁ ≃ₗ[ℂ] Inter θ) : DenseRange (capMap Q) := by
  have h : range (capMap Q) = range (interGraph θ) := Q.surjective.range_comp (interGraph θ)
  unfold DenseRange
  rw [h]
  exact interGraph_dense θ

/-- The hypotheses on `Q : X¹ → E₀ ∩ E_*` as a map R into `E_*`: the bounds of `Z(Qh)`, of the
coordinate size `D(Qh) = ‖D_x²v‖₂ + ‖D_xw‖₂`, of `D_g(Qh)` and of `‖λh‖₂`. -/
structure CapBounds (g : Space → Form Space) (C : ℝ) (R : X₁ →ₗ[ℂ] Graph θ) : Prop where
  one_le : 1 ≤ C
  position : ∀ h, sizeZ g (Graph.position (R h)) ≤ ENNReal.ofReal (capFactor * C * ‖value h‖)
  coordinate : ∀ h, ‖Graph.hessian (R h)‖ + ‖(Graph.velocity (R h)).gradient‖ ≤
    capFactor * C * ‖radius h‖
  geometric : ∀ h, sizeTwo g (R h) ≤ ENNReal.ofReal (capFactor * C * ‖radius h‖)
  inverse : ∀ h, ENNReal.ofReal ‖radius h‖ ≤ ENNReal.ofReal (C / capFactor) * sizeTwo g (R h)

/-- A pair with vanishing second derivatives and vanishing velocity is zero. -/
theorem graph_eq_zero {y : Graph θ} (h₁ : Graph.hessian y = 0) (h₂ : Graph.velocity y = 0) :
    y = 0 := by
  refine Graph.ext ?_ (h₂.trans (map_zero _).symm)
  rw [map_zero]
  have h₃ := (covector_six (graph_localH1 y) (differential_mem _) (second_mem _)).2
  rw [← norm_hessian_eq,h₁,norm_zero,ENNReal.ofReal_zero,mul_zero] at h₃
  have h₄ := (eLpNorm_eq_zero_iff ((covector_six (graph_localH1 y) (differential_mem _)
    (second_mem _)).1.1) (by norm_num)).mp (le_antisymm h₃ zero_le)
  have h₅ := norm_gradient_eq (Graph.position y)
  rw [eLpNorm_congr_ae h₄,eLpNorm_zero,ENNReal.ofReal_eq_zero] at h₅
  exact norm_eq_zero.mp (le_antisymm (h₅.trans' (le_of_eq
    (Sobolev.Homogeneous.DotH1.norm_gradient _).symm)) (norm_nonneg _))

theorem weighted_norm (h : X₁) : ‖weighted h‖ = ‖radius h‖ := by
  rw [← weighted_eq,LinearIsometryEquiv.norm_map]

section Abstract

variable {E X Y : Type*} [AddCommGroup E] [Module ℂ E] [NormedAddCommGroup X]
  [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]

/-- A linear map on a dense subspace which is comparable with a continuous size p extends, and the
estimates pass to the extension. -/
theorem extension_bounds {P : E →ₗ[ℂ] X} (hP : DenseRange P) (T₀ : E →ₗ[ℂ] Y) {a b c : ℝ}
    {p q : X → ℝ} (hp : Continuous p) (hq : Continuous q) (hc : ∀ x, p x ≤ c * ‖x‖) (ha : 0 ≤ a)
    (h₁ : ∀ u, ‖T₀ u‖ ≤ a * p (P u)) (h₂ : ∀ u, p (P u) ≤ b * ‖T₀ u‖)
    (h₃ : ∀ u, q (P u) ≤ b * ‖T₀ u‖) : ∃ T : X →L[ℂ] Y, (∀ u, T (P u) = T₀ u) ∧
      (∀ x, ‖T x‖ ≤ a * p x) ∧ (∀ x, p x ≤ b * ‖T x‖) ∧ ∀ x, q x ≤ b * ‖T x‖ := by
  have hb : ∀ u, ‖T₀ u‖ ≤ a * c * ‖P u‖ := fun u => (h₁ u).trans (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hc _) ha)
  have hT (u : E) : T₀.extendOfNorm P (P u) = T₀ u :=
    LinearMap.extendOfNorm_eq hP ⟨_,hb⟩ u
  generalize T₀.extendOfNorm P = T at hT
  refine ⟨T,hT,fun x => ?_,fun x => ?_,fun x => ?_⟩
  · refine hP.induction_on (p := fun x => ‖T x‖ ≤ a * p x) x
      (isClosed_le T.continuous.norm (hp.const_mul a)) fun u => ?_
    rw [hT]
    exact h₁ u
  · refine hP.induction_on (p := fun x => p x ≤ b * ‖T x‖) x
      (isClosed_le hp (T.continuous.norm.const_mul b)) fun u => ?_
    rw [hT]
    exact h₂ u
  · refine hP.induction_on (p := fun x => q x ≤ b * ‖T x‖) x
      (isClosed_le hq (T.continuous.norm.const_mul b)) fun u => ?_
    rw [hT]
    exact h₃ u

end Abstract

section Extend

variable {R : X₁ →ₗ[ℂ] Graph θ} (hG : SliceMetric g Λ L) (hR : CapBounds g C R)
include hG hR

/-- The estimates in terms of the norm of `Ẋ₁`. -/
theorem CapBounds.inverse_bounds (h : X₁) :
    ‖weighted h‖ ≤ C / capFactor * (sizeTwo g (R h)).toReal ∧
    (sizeTwo g (R h)).toReal ≤ capFactor * C * ‖weighted h‖ ∧
    ‖Graph.hessian (R h)‖ + ‖Graph.velocity (R h)‖ ≤ capFactor * C * ‖weighted h‖ := by
  have hF := capFactor_pos
  have hC : 0 < C := zero_lt_one.trans_le hR.one_le
  have h₀ := weighted_norm h
  have h₁ := hR.inverse h
  have h₂ := hR.geometric h
  have h₃ := hR.coordinate h
  have h₄ := slice_sizeTwo_top hG (R h)
  generalize R h = y at h₁ h₂ h₃ h₄ ⊢
  generalize ‖weighted h‖ = p at h₀ ⊢
  subst h₀
  refine ⟨?_,ENNReal.toReal_le_of_le_ofReal
    (mul_nonneg (mul_nonneg hF.le hC.le) (norm_nonneg _)) h₂,h₃⟩
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h₄) h₁
  rwa [ENNReal.toReal_mul,ENNReal.toReal_ofReal (norm_nonneg _),
    ENNReal.toReal_ofReal (div_nonneg hC.le hF.le)] at h

omit hR in
theorem slice_sizeTwo_real (y : Graph θ) :
    (sizeTwo g y).toReal ≤ graphConstant Λ * (1 + L) * ‖y‖ := by
  have hc : 0 ≤ graphConstant Λ * (1 + L) :=
    (Real.rpow_nonneg hG.pos.le _).trans (constant_bounds hG).1
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top enorm_ne_top)
    (slice_sizeTwo_le hG y)
  rwa [ENNReal.toReal_mul,ENNReal.toReal_ofReal hc,toReal_enorm] at h

/-- The inverse of Q extends to a bounded map T on the completed graph space, and all estimates pass
to the extension. -/
theorem CapBounds.exists_extension (hd : DenseRange R) : ∃ T : Graph θ →L[ℂ] Weighted,
    (∀ h : X₁, T (R h) = weighted h) ∧
    (∀ y, ‖T y‖ ≤ C / capFactor * (sizeTwo g y).toReal) ∧
    (∀ y, (sizeTwo g y).toReal ≤ capFactor * C * ‖T y‖) ∧
    ∀ y, ‖Graph.hessian y‖ + ‖Graph.velocity y‖ ≤ capFactor * C * ‖T y‖ := by
  have hF := capFactor_pos
  have hC : 0 < C := zero_lt_one.trans_le hR.one_le
  have hc : Continuous fun y : Graph θ => (sizeTwo g y).toReal :=
    ENNReal.continuousOn_toReal.comp_continuous (slice_sizeTwo_continuous hG)
      fun y => slice_sizeTwo_top hG y
  have hq : Continuous fun y : Graph θ => ‖Graph.hessian y‖ + ‖Graph.velocity y‖ :=
    Graph.hessian.continuous.norm.add Graph.velocity.continuous.norm
  exact extension_bounds hd (weighted : X₁ →ₗ[ℂ] Weighted) hc hq (slice_sizeTwo_real hG)
    (div_nonneg hC.le hF.le) (fun h => (hR.inverse_bounds hG h).1)
    (fun h => (hR.inverse_bounds hG h).2.1) fun h => (hR.inverse_bounds hG h).2.2

omit hG hR in
/-- The inverse of the cap map is continuous as soon as it is bounded for the graph norm. -/
theorem CapGraph.inverse_continuous {A : CapGraph g θ} {c : ℝ}
    (h : ∀ y, ‖A.map.symm y‖ ≤ c * capSize g y) : Continuous A.map.symm := by
  obtain ⟨Λ,L,hG⟩ := A.metric
  refine (A.map.symm.toLinearMap.mkContinuous (|c| * (graphConstant Λ * (1 + L)))
    fun y => ?_).continuous
  refine (h y).trans ?_
  have hp : 0 ≤ capSize g y := add_nonneg ENNReal.toReal_nonneg (mul_nonneg θ.2.1.le
    ENNReal.toReal_nonneg)
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_right (le_abs_self c) hp).trans
    (mul_le_mul_of_nonneg_left (CapGraph.capSize_equiv hG y).1 (abs_nonneg _))

omit hG hR in
/-- An injective bounded map T into `Ẋ₁` whose norm is comparable with `D_g` gives a cap map on the
range of T, with the two bounds in the norm `‖λh‖₂ + θZ`. -/
theorem graph_of_map (hG : SliceMetric g Λ L) (T : Graph θ →L[ℂ] Weighted)
    (hi : Function.Injective T.toLinearMap) {a b : ℝ}
    (h₁ : ∀ y, ‖T y‖ ≤ a * (sizeTwo g y).toReal) (h₂ : ∀ y, (sizeTwo g y).toReal ≤ b * ‖T y‖) :
    ∃ A : CapGraph g θ, (∀ y, A.pair (A.map.symm y) = T y) ∧
      (∀ y, ‖A.map.symm y‖ ≤ max 1 a * capSize g y) ∧
      ∀ k : A.Pairs, capSize g (A.map k) ≤ max 1 b * ‖k‖ := by
  let A : CapGraph g θ := ⟨⟨Λ,L,hG⟩,LinearMap.range T.toLinearMap,
    (LinearEquiv.ofInjective T.toLinearMap hi).symm⟩
  have hs (y : Graph θ) : A.pair (A.map.symm y) = T y := rfl
  generalize A = A at hs
  have hp (k : A.Pairs) : A.pair k = T (A.map k) := by rw [← hs,A.map.symm_apply_apply]
  have hz (y : Graph θ) : 0 ≤ (θ:ℝ) * (sizeZ g (Graph.position y)).toReal :=
    mul_nonneg θ.2.1.le ENNReal.toReal_nonneg
  refine ⟨A,hs,fun y => ?_,fun k => ?_⟩
  · rw [A.norm_eq,hs,A.map.apply_symm_apply,capSize,mul_add]
    exact add_le_add ((h₁ y).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      ENNReal.toReal_nonneg)) (le_mul_of_one_le_left (hz y) (le_max_left _ _))
  · rw [A.norm_eq,capSize,mul_add,hp k]
    exact add_le_add ((h₂ _).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (norm_nonneg _))) (le_mul_of_one_le_left (hz _) (le_max_left _ _))

omit hG hR in
theorem spectral_parts (h : X₁) : ‖value h‖ ≤ ‖h‖ ∧ ‖radius h‖ ≤ ‖h‖ := by
  have e := FIO.graph_norm h
  exact ⟨(sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by nlinarith [sq_nonneg ‖radius h‖]),
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by nlinarith [sq_nonneg ‖value h‖])⟩

omit hG in
/-- The map `X¹ → X_*` is bounded, so the core is dense in `X_*`. -/
theorem CapBounds.core_dense (hd : DenseRange R) {A : CapGraph g θ} {c : ℝ}
    (hA : ∀ y, ‖A.map.symm y‖ ≤ c * capSize g y)
    (hk : ∀ h : X₁, A.pair (A.map.symm (R h)) = weighted h) :
    Dense {k : A.Pairs | ∃ u : Core, A.pair k = homogeneous u} := by
  have hF := capFactor_pos
  have hC : 0 < C := zero_lt_one.trans_le hR.one_le
  let j : X₁ →ₗ[ℂ] A.Pairs := A.map.symm.toLinearMap ∘ₗ R
  have hj : Continuous j := (j.mkContinuous (1 + capFactor * C) fun h => by
    change ‖A.map.symm (R h)‖ ≤ _
    have h₄ : (sizeZ g (Graph.position (R h))).toReal ≤ capFactor * C * ‖value h‖ :=
      ENNReal.toReal_le_of_le_ofReal (by positivity) (hR.position h)
    rw [A.norm_eq,hk,A.map.apply_symm_apply,weighted_norm,add_mul,one_mul]
    exact add_le_add (spectral_parts h).2
      ((mul_le_of_le_one_left ENNReal.toReal_nonneg θ.2.2).trans
        (h₄.trans (mul_le_mul_of_nonneg_left (spectral_parts h).1 (by positivity))))).continuous
  have hd' : DenseRange j :=
    A.map.symm.surjective.denseRange.comp hd (CapGraph.inverse_continuous hA)
  refine (hd'.comp intersection_dense hj).mono ?_
  rintro _ ⟨u,rfl⟩
  exact ⟨u,hk (includeCore u)⟩

/-- The space `X_* = L(E_*)` with the inverse of the extension as cap map. On `X¹` this map is Q. -/
theorem CapBounds.exists_graph (hd : DenseRange R) : ∃ A : CapGraph g θ,
    A.Bounded (max 1 (C / capFactor)) (max 1 (capFactor * C)) ∧
      ∀ h : X₁, ∃ k : A.Pairs, A.pair k = weighted h ∧ A.map k = R h := by
  obtain ⟨T,hT,h₁,h₂,h₃⟩ := hR.exists_extension hG hd
  have hi : Function.Injective T.toLinearMap := (injective_iff_map_eq_zero T.toLinearMap).mpr
    fun y hy => by
      have h := h₃ y
      rw [show T y = 0 from hy,norm_zero,mul_zero] at h
      have a := norm_nonneg (Graph.hessian y)
      have b := norm_nonneg (Graph.velocity y)
      exact graph_eq_zero (norm_eq_zero.mp (by linarith)) (norm_eq_zero.mp (by linarith))
  obtain ⟨A,hs,i₁,i₂⟩ := graph_of_map hG T hi h₁ h₂
  have hk (h : X₁) : A.pair (A.map.symm (R h)) = weighted h := (hs _).trans (hT h)
  exact ⟨A,⟨i₁,i₂,fun u => ⟨_,hk (includeCore u)⟩,hR.core_dense hd i₁ hk⟩,
    fun h => ⟨_,hk h,A.map.apply_symm_apply _⟩⟩

/-- Lemma `st:fb179-1:cap-graph` on one slice. The space `X_*` with its norm is a separable Banach
space, the cap map is a bounded isomorphism which extends Q, the inverse has norm at most
`max(1,C/c_F)`, the core is dense, and the space, the norm and the map are determined by the
values of Q on the core. -/
theorem CapBounds.cap_graph (hd : DenseRange R) : ∃ A : CapGraph g θ,
    A.Bounded (max 1 (C / capFactor)) (max 1 (capFactor * C)) ∧
    CompleteSpace A.Pairs ∧ SeparableSpace A.Pairs ∧
    (∃ T : A.Pairs ≃L[ℂ] Graph θ, ∀ h, T h = A.map h) ∧
    (∀ h : X₁, ∃ k : A.Pairs, A.pair k = weighted h ∧ A.map k = R h) ∧
    ∀ (A' : CapGraph g θ) (c c' : ℝ), A'.Bounded c c' → (∀ (u : Core) (k : A'.Pairs),
      A'.pair k = homogeneous u → A'.map k = R (includeCore u)) → A' = A := by
  obtain ⟨A,hA,hq⟩ := hR.exists_graph hG hd
  refine ⟨A,hA,hA.complete,hA.separable,hA.exists_equiv,hq,fun A' c c' hA' h => ?_⟩
  refine hA'.unique hA fun u k k' hk hk' => (h u k hk).trans ?_
  obtain ⟨l,hl,hl'⟩ := hq (includeCore u)
  rw [← hl',A.pair_injective (hk'.trans hl.symm)]

end Extend

/-- Lemma `st:fb179-1:cap-graph` at the initial time of the metrics on `[0,S]`. -/
theorem cap_graph {leaf : ℝ → Space → Form Space} {S : ℝ} (hL : LeafMetrics leaf 0 S Λ)
    (hS : metricSlope leaf 0 S < ⊤) {Q : X₁ ≃ₗ[ℂ] Inter θ}
    (hQ : CapBounds (leaf 0) C (capMap Q)) : ∃ A : CapGraph (leaf 0) θ,
      A.Bounded (max 1 (C / capFactor)) (max 1 (capFactor * C)) ∧
      CompleteSpace A.Pairs ∧ SeparableSpace A.Pairs ∧
      (∃ T : A.Pairs ≃L[ℂ] Graph θ, ∀ h, T h = A.map h) ∧
      (∀ h : X₁, ∃ k : A.Pairs, A.pair k = weighted h ∧ A.map k = capMap Q h) ∧
      ∀ (A' : CapGraph (leaf 0) θ) (c c' : ℝ), A'.Bounded c c' → (∀ (u : Core) (k : A'.Pairs),
        A'.pair k = homogeneous u → A'.map k = capMap Q (includeCore u)) → A' = A :=
  hQ.cap_graph (hL.slice hS (left_mem_Icc.mpr hL.lt.le)) (capMap_dense Q)

end Curvature.ProductSlab
