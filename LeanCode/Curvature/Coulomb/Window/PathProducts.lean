import Curvature.Coulomb.Window.Paths

/-!
# Products and derivatives of paths in the coordinate spaces

The families of `st:fd042-1:bounded-slices` are closed under linear maps, sums and the products
`C_b^r × C_b^r → C_b^r` and `C_b^r × Hʳ → Hʳ`. A path in `Hʳ⁺²` with continuous members is a path
in `C_b^r`, and the partial derivatives of a path in `Hʳ⁺¹` with smooth members are paths in `Hʳ`.
These rules are used in `st:fd042-1:fermi-frame` and `st:fd042-1:connection-bounds`.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology BoundedContinuousFunction
noncomputable section

namespace Curvature.Coulomb.Window

open Weighted (JetIndex X degree)
open Connection
open Connection.Buffer (Cb H path_iff path_singleton)
open Sobolev (axis classicalGradient Gradient)
open Mixed (derivs unitIndex)

variable {a b : ℝ} {k : ℕ∞} {r : ℕ}

section Path

variable {F G Y : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
    [NormedSpace ℝ G] [NormedAddCommGroup Y] [NormedSpace ℝ Y] {y : ℝ → F} {z : ℝ → G}

theorem path_bilinear (T : F →L[ℝ] G →L[ℝ] Y) (h : Buffer.Path a b k y)
    (h' : Buffer.Path a b k z) : Buffer.Path a b k fun t => T (y t) (z t) :=
  Buffer.Path.comp (path_prod h h') (H := fun p : F × G => T p.1 p.2) (U := univ)
    ((T.contDiff.comp contDiff_fst).clm_apply contDiff_snd).contDiffOn (mapsTo_univ _ _)

theorem path_add {y z : ℝ → F} (h : Buffer.Path a b k y) (h' : Buffer.Path a b k z) :
    Buffer.Path a b k fun t => y t + z t :=
  Buffer.Path.comp (path_prod h h') (H := fun p : F × F => p.1 + p.2) (U := univ)
    (contDiff_fst.add contDiff_snd).contDiffOn (mapsTo_univ _ _)

end Path

/-- A bilinear map between finite-dimensional spaces as a bounded bilinear map. -/
def bilinear {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] (B : E →ₗ[ℝ] F →ₗ[ℝ] G) :
    E →L[ℝ] F →L[ℝ] G :=
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp B)

section Bounded

variable {U V W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem BoundedPath.congr {f g : ℝ → X → V} (h : BoundedPath a b k r f)
    (he : ∀ t ∈ Icc a b, g t = f t) : BoundedPath a b k r g := by
  obtain ⟨F,hF,h⟩ := h
  exact ⟨F,hF,fun t ht => (h t ht).trans (he t ht).symm⟩

/-- A family that does not depend on time. -/
theorem boundedPath_const {f : X → V} (h : ∃ u : Cb r V, Cb.field u = f) (a b : ℝ) :
    BoundedPath a b k r fun _ => f := by
  obtain ⟨u,h⟩ := h
  exact ⟨fun _ => u,path_const _ _ _,fun _ _ => h⟩

theorem BoundedPath.linear {f : ℝ → X → V} (h : BoundedPath a b k r f) (T : V →L[ℝ] W) :
    BoundedPath a b k r fun t x => T (f t x) := by
  obtain ⟨F,hF,he⟩ := h
  obtain ⟨S,hS⟩ := exists_map r T
  exact ⟨fun t => S (F t),path_linear hF S,fun t ht => funext fun x => by rw [hS,he t ht]⟩

/-- The product of two paths in `C_b^r`. -/
theorem BoundedPath.apply₂ (T : U →L[ℝ] V →L[ℝ] W) {f : ℝ → X → U} {g : ℝ → X → V}
    (hf : BoundedPath a b k r f) (hg : BoundedPath a b k r g) :
    BoundedPath a b k r fun t x => T (f t x) (g t x) := by
  obtain ⟨F,hF,hf⟩ := hf
  obtain ⟨G,hG,hg⟩ := hg
  refine ⟨fun t => Cb.multiply r T (F t) (G t),path_bilinear _ hF hG,fun t ht => ?_⟩
  rw [Cb.multiply_apply,hf t ht,hg t ht]

theorem BoundedPath.add {f g : ℝ → X → V} (hf : BoundedPath a b k r f)
    (hg : BoundedPath a b k r g) : BoundedPath a b k r fun t x => f t x + g t x := by
  obtain ⟨F,hF,hf⟩ := hf
  obtain ⟨G,hG,hg⟩ := hg
  refine ⟨fun t => F t + G t,path_add hF hG,fun t ht => funext fun x => ?_⟩
  exact congrArg₂ (· + ·) (congrFun (hf t ht) x) (congrFun (hg t ht) x)

theorem boundedPath_zero : BoundedPath a b k r fun _ (_ : X) => (0:V) :=
  boundedPath_const ⟨0,rfl⟩ a b

theorem BoundedPath.sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → X → V}
    (h : ∀ i ∈ s, BoundedPath a b k r (f i)) :
    BoundedPath a b k r fun t x => ∑ i ∈ s, f i t x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact boundedPath_zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- A path into the bounded functions is smooth on every slice up to its order. -/
theorem BoundedPath.contDiff {f : ℝ → X → V} (h : BoundedPath a b k r f) {t : ℝ}
    (ht : t ∈ Icc a b) : ContDiff ℝ r (f t) := by
  obtain ⟨F,-,h⟩ := h
  exact h t ht ▸ Cb.regular _

theorem BoundedPath.mono {q : ℕ} (hq : q ≤ r) {f : ℝ → X → V} (h : BoundedPath a b k r f) :
    BoundedPath a b k q f := by
  obtain ⟨F,hF,he⟩ := h
  have hd : degree (0 : Weighted.Index) + q ≤ r := by simpa using hq
  refine ⟨fun t => Cb.derivative hd (F t),path_linear hF _,fun t ht => ?_⟩
  rw [Cb.derivative_field,Mixed.derivs_zero,he t ht]

/-- The partial derivatives of a path in `C_b^{r+1}`. -/
theorem BoundedPath.partial {f : ℝ → X → V} (h : BoundedPath a b k (r+1) f) (i : Fin 3) :
    BoundedPath a b k r fun t x => fderiv ℝ (f t) x (axis i) := by
  obtain ⟨F,hF,he⟩ := h
  have hd : degree (unitIndex i) + r ≤ r+1 := by rw [Weighted.degree_unit]; omega
  refine ⟨fun t => Cb.derivative hd (F t),path_linear hF _,fun t ht => funext fun x => ?_⟩
  have hs := Buffer.step (r := r+1) (α := 0) (Cb.regular (F t)) (by simp) i x
  rw [zero_add,Mixed.derivs_zero] at hs
  rw [Cb.derivative_field,hs,he t ht]

end Bounded

section Sobolev

variable {U V W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

theorem SobolevPath.congr {f g : ℝ → X → V} (h : SobolevPath a b k r f)
    (he : ∀ t ∈ Icc a b, g t = f t) : SobolevPath a b k r g := by
  obtain ⟨F,hF,h⟩ := h
  exact ⟨F,hF,fun t ht => he t ht ▸ h t ht⟩

theorem sobolevPath_const {f : X → V} (h : ∃ u : H r V, H.value r u =ᵐ[volume] f) (a b : ℝ) :
    SobolevPath a b k r fun _ => f := by
  obtain ⟨u,h⟩ := h
  exact ⟨fun _ => u,path_const _ _ _,fun _ _ => h⟩

/-- The product of a path in `C_b^r` and a path in `Hʳ`. -/
theorem SobolevPath.apply₂ (T : U →L[ℝ] V →L[ℝ] W) {f : ℝ → X → U} {g : ℝ → X → V}
    (hf : BoundedPath a b k r f) (hg : SobolevPath a b k r g) :
    SobolevPath a b k r fun t x => T (f t x) (g t x) := by
  obtain ⟨F,hF,hf⟩ := hf
  obtain ⟨G,hG,hg⟩ := hg
  refine ⟨fun t => H.multiply r T (F t) (G t),path_bilinear _ hF hG,fun t ht => ?_⟩
  filter_upwards [H.multiply_ae T (F t) (G t),hg t ht] with x h₁ h₂
  rw [h₁,h₂,hf t ht]

theorem one_bounded (r : ℕ) : ∃ u : Cb r ℝ, Cb.field u = fun _ : X => (1:ℝ) :=
  (Cb.exists_iff r _).mpr ⟨contDiff_const,fun α => by
    obtain ⟨c,hc⟩ := derivs_const α.val (1:ℝ)
    exact ⟨‖c‖,fun x => by rw [hc]⟩⟩

theorem SobolevPath.linear {f : ℝ → X → V} (h : SobolevPath a b k r f) (T : V →L[ℝ] W) :
    SobolevPath a b k r fun t x => T (f t x) := by
  let B : ℝ →L[ℝ] V →L[ℝ] W := ContinuousLinearMap.smulRightL ℝ ℝ (V →L[ℝ] W)
    (ContinuousLinearMap.id ℝ ℝ) T
  refine (SobolevPath.apply₂ B (boundedPath_const (one_bounded r) a b) h).congr fun t _ => ?_
  exact funext fun x => (one_smul ℝ (T (f t x))).symm

theorem SobolevPath.add {f g : ℝ → X → V} (hf : SobolevPath a b k r f)
    (hg : SobolevPath a b k r g) : SobolevPath a b k r fun t x => f t x + g t x := by
  obtain ⟨F,hF,hf⟩ := hf
  obtain ⟨G,hG,hg⟩ := hg
  refine ⟨fun t => F t + G t,path_add hF hG,fun t ht => ?_⟩
  rw [map_add]
  filter_upwards [hf t ht,hg t ht,Lp.coeFn_add (H.value r (F t)) (H.value r (G t))] with x h₁ h₂ h
  rw [h,Pi.add_apply,h₁,h₂]

theorem sobolevPath_zero : SobolevPath a b k r fun _ (_ : X) => (0:V) := by
  refine sobolevPath_const ⟨0,?_⟩ a b
  rw [map_zero]
  exact Lp.coeFn_zero _ _ _

theorem SobolevPath.sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → X → V}
    (h : ∀ i ∈ s, SobolevPath a b k r (f i)) :
    SobolevPath a b k r fun t x => ∑ i ∈ s, f i t x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact sobolevPath_zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- Paths in `Hʳ⁺²` with continuous members are paths in `C_b^r`. -/
theorem SobolevPath.bounded {f : ℝ → X → V} (h : SobolevPath a b k (r+2) f)
    (hc : ∀ t ∈ Icc a b, Continuous (f t)) : BoundedPath a b k r f := by
  obtain ⟨F,hF,he⟩ := h
  refine ⟨fun t => H.embedding r (F t),path_linear hF _,fun t ht => ?_⟩
  exact (Continuous.ae_eq_iff_eq volume (Cb.regular _).continuous (hc t ht)).mp
    ((H.embedding_ae (F t)).trans (he t ht))

/-- The continuous representative of a product. -/
theorem embedding_multiply (T : U →L[ℝ] V →L[ℝ] W) (u : Cb (r+2) U) (v : H (r+2) V) {c : X → V}
    (hc : Continuous c) (hv : H.value (r+2) v =ᵐ[volume] c) (x : X) :
    Cb.field (H.embedding r (H.multiply (r+2) T u v)) x = T (Cb.field u x) (c x) := by
  refine congrFun ((Continuous.ae_eq_iff_eq volume (Cb.regular _).continuous
    ((T.continuous.comp (Cb.regular u).continuous).clm_apply hc)).mp ?_) x
  filter_upwards [H.embedding_ae (H.multiply (r+2) T u v),H.multiply_ae T u v,hv] with x h₁ h₂ h₃
  rw [h₁,h₂,h₃]
  rfl

theorem embedding_continuous (v : H (r+2) V) : Continuous (Cb.field (H.embedding r v)) :=
  (Cb.regular _).continuous

theorem embedding_add (u v : H (r+2) V) (x : X) : Cb.field (H.embedding r (u + v)) x =
    Cb.field (H.embedding r u) x + Cb.field (H.embedding r v) x := by
  rw [map_add]
  rfl

theorem SobolevPath.mono {q : ℕ} (hq : q ≤ r) {f : ℝ → X → V} (h : SobolevPath a b k r f) :
    SobolevPath a b k q f := by
  letI := FiniteDimensional.complete ℝ V
  obtain ⟨F,hF,he⟩ := h
  have hd : degree (0 : Weighted.Index) + q ≤ r := by simpa using hq
  refine ⟨fun t => H.derivative hd (F t),path_linear hF _,fun t ht => ?_⟩
  have h := (Sobolev.weakPartial_zero_iff.mp (H.derivative_weak hd (F t))).2
  rw [TopologicalSpace.Opens.coe_top,Measure.restrict_univ] at h
  exact h.symm.trans (he t ht)

/-- The partial derivatives of a path in `Hʳ⁺¹` with smooth members. -/
theorem SobolevPath.partial {f : ℝ → X → V} (h : SobolevPath a b k (r+1) f)
    (hs : ∀ t ∈ Icc a b, ContDiff ℝ ∞ (f t)) (i : Fin 3) :
    SobolevPath a b k r fun t x => fderiv ℝ (f t) x (axis i) := by
  letI := FiniteDimensional.complete ℝ V
  obtain ⟨F,hF,he⟩ := h
  have hd : degree (unitIndex i) + r ≤ r+1 := by rw [Weighted.degree_unit]; omega
  refine ⟨fun t => H.derivative hd (F t),path_linear hF _,fun t ht => ?_⟩
  have h₁ := H.derivative_weak hd (F t)
  have h₂ : Sobolev.HasWeakPartial ⊤ (unitIndex i) (f t) fun x => fderiv ℝ (f t) x (axis i) := by
    rw [Sobolev.HasWeakPartial,Weighted.coordinateDirections_unit]
    exact Sobolev.directional_weak (vs := [axis i])
      (((hs t ht).of_le (m := ((1:ℕ) : ℕ∞ω)) (by simp)).contDiffOn) (by simp)
  have h₃ := (h₁.congr (by simpa using he t ht) .rfl).unique h₂
  rwa [TopologicalSpace.Opens.coe_top,Measure.restrict_univ] at h₃

/-- The gradient of a path in `Hʳ⁺¹` with smooth members. -/
theorem SobolevPath.gradient {f : ℝ → X → V} (h : SobolevPath a b k (r+1) f)
    (hs : ∀ t ∈ Icc a b, ContDiff ℝ ∞ (f t)) :
    SobolevPath a b k r fun t => classicalGradient (f t) := by
  let T (i : Fin 3) : V →L[ℝ] Gradient 3 V :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => V).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.single ℝ (fun _ : Fin 3 => V) i)
  have hh := SobolevPath.sum Finset.univ fun i _ => (h.partial hs i).linear (T i)
  refine hh.congr fun t _ => funext fun x => PiLp.ext fun j => ?_
  rw [WithLp.ofLp_sum,Finset.sum_apply]
  refine ((Finset.sum_eq_single j (fun i _ hi => ?_) fun h => absurd (Finset.mem_univ j) h).trans
    ?_).symm
  · exact Pi.single_eq_of_ne (M := fun _ : Fin 3 => V) hi.symm _
  · exact Pi.single_eq_same (M := fun _ : Fin 3 => V) j _

/-- The components of a path of gradients. -/
theorem SobolevPath.component {f : ℝ → X → V}
    (h : SobolevPath a b k r fun t => classicalGradient (f t)) (i : Fin 3) :
    SobolevPath a b k r fun t x => fderiv ℝ (f t) x (axis i) :=
  h.linear (PiLp.proj 2 (fun _ : Fin 3 => V) i : Gradient 3 V →L[ℝ] V)

end Sobolev
end Curvature.Coulomb.Window
