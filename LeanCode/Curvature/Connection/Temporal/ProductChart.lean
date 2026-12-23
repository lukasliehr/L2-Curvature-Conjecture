import Curvature.Connection.Entries.Acceleration
import Curvature.Connection.Setting.Operators
import Curvature.Connection.Setting.Scalar
import Curvature.Connection.Temporal.Smooth
import Curvature.Optical.NormalizedPhase.Manifold.Metric
import Curvature.ProductSlab.Pullback

/-!
# Product coordinates for a connection setting

For `st:fd040-2:normal-product` and `st:fd038-2:normal`. The setting with its adapted frame is
written in coordinates `(t,x)` with values in a set `Ω` of `ℝ × ℝ³`. In these coordinates the
metric is `-n² dt² + h` and `e_i = E_i^α ∂_α`. The set can be a closed time interval times `ℝ³`
or an open set. Commuting coordinate fields and the Koszul identity give the covariant derivative
in terms of derivatives within `Ω`, also at the caps.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Connection.Temporal

open Harmonic (X)
open Chart (Form)
open Bel (ChartSmooth)
open Optical.NormalData (Event)
open Optical.ClosedData (productForm productForm_apply)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}

/-- Coordinates `(t,x)` with values in `Ω` in which the metric is `-n² dt² + h` and the spatial
frame has the components `E_i^α`. The coefficients have smooth extensions near every point. -/
structure ProductChart (C : Setting I g t) (Ω : Set Event) where
  map : M → Event
  etale : ProductSlab.Etale I 𝓘(ℝ,Event) map
  embedding : Topology.IsEmbedding map
  range_eq : range map = Ω
  unique : UniqueDiffOn ℝ Ω
  clock : ∀ p, (map p).1 = t p
  n : Event → ℝ
  h : Event → Form X
  frame : Fin 3 → Event → X
  smooth_n : ChartSmooth Ω n
  smooth_h : ChartSmooth Ω h
  smooth_frame : ∀ i, ChartSmooth Ω (frame i)
  n_pos : ∀ {z}, z ∈ Ω → 0 < n z
  h_symm : ∀ {z}, z ∈ Ω → ∀ u v, h z u v = h z v u
  h_pos : ∀ {z}, z ∈ Ω → ∀ v, v ≠ 0 → 0 < h z v v
  metric : ∀ p u v, g p u v = productForm (n (map p)) (h (map p))
    (mfderiv I 𝓘(ℝ,Event) map p u) (mfderiv I 𝓘(ℝ,Event) map p v)
  frame_eq : ∀ i p, mfderiv I 𝓘(ℝ,Event) map p (C.e i.succ p) = ((0 : ℝ),frame i (map p))

theorem model_chart (a z : Event) :
    chartD 𝓘(ℝ,Event) a z = ContinuousLinearMap.id ℝ Event := by
  rw [chartD,extChartAt_model_space_eq_id]
  exact mfderiv_id

namespace ProductChart

variable {C : Setting I g t} {Ω : Set Event} (P : ProductChart C Ω)

/-- The differential of the coordinates. -/
def dι (p : M) : TangentSpace I p →L[ℝ] Event := mfderiv I 𝓘(ℝ,Event) P.map p

theorem mem (p : M) : P.map p ∈ Ω := P.range_eq.subset (mem_range_self p)

include P in
theorem exists_point {z : Event} (hz : z ∈ Ω) : ∃ p, P.map p = z := by
  rw [← P.range_eq] at hz
  exact hz

theorem dι_injective (p : M) : Function.Injective (P.dι p) := (P.etale.invertible p).injective

/-- The chain rule within `Ω`. -/
theorem has_deriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Event → F} {p : M}
    (hf : DifferentiableWithinAt ℝ f Ω (P.map p)) :
    HasMFDerivAt I 𝓘(ℝ,F) (f ∘ P.map) p ((fderivWithin ℝ f Ω (P.map p)).comp (P.dι p)) :=
  hasMFDerivWithinAt_univ.mp (hf.hasFDerivWithinAt.hasMFDerivWithinAt.comp p
    (P.etale.mdiff p).hasMFDerivAt.hasMFDerivWithinAt fun q _ => P.mem q)

theorem deriv {f : Event → ℝ} (hf : ChartSmooth Ω f) (p : M) (v : TangentSpace I p) :
    mvfderiv I (f ∘ P.map) p v = fderivWithin ℝ f Ω (P.map p) (P.dι p v) :=
  DFunLike.congr_fun (P.has_deriv (hf.diff (P.mem p))).mfderiv v

/-- A smooth local extension of the coordinates in a chart, with its invertible derivative. -/
theorem chart_extension (p a : M) (hp : p ∈ (extChartAt I a).source) :
    ∃ (φ : E → Event) (U : Set E), IsOpen U ∧ extChartAt I a p ∈ U ∧ ContDiffOn ℝ ∞ φ U ∧
      (∀ q ∈ (extChartAt I a).source, extChartAt I a q ∈ U → φ (extChartAt I a q) = P.map q ∧
        ∀ v, fderiv ℝ φ (extChartAt I a q) (chartD I a q v) = P.dι q v) ∧
      (fderiv ℝ φ (extChartAt I a p)).IsInvertible := by
  obtain ⟨φ,U,R⟩ := P.etale.extensions p a (P.map p) hp (mem_extChartAt_source _)
  have hr (q : M) (hq : q ∈ (extChartAt I a).source) (hU : extChartAt I a q ∈ U)
      (v : TangentSpace I q) :
      fderiv ℝ φ (extChartAt I a q) (chartD I a q v) = P.dι q v := by
    rw [R.deriv hq hU (P.etale.mdiff q),model_chart]
    rfl
  refine ⟨φ,U,R.isOpen,R.mem,R.smooth,fun q hq hU => ⟨?_,hr q hq hU⟩,?_⟩
  · have h := R.agrees q hq hU
    rwa [extChartAt_model_space_eq_id] at h
  · obtain ⟨c,hc⟩ := chartD_invertible I hp
    refine ⟨c.symm.trans (P.etale.push p),ContinuousLinearMap.ext fun u => ?_⟩
    obtain ⟨v,rfl⟩ := c.surjective u
    change P.etale.push p (c.symm (c v)) = _
    rw [c.symm_apply_apply,P.etale.push_apply,
      show c v = chartD I a p v from DFunLike.congr_fun hc v,hr p hp R.mem]
    rfl

/-- A smooth function of the coordinates is a smooth function on the manifold. -/
theorem scalar {f : Event → ℝ} (hf : ChartSmooth Ω f) : SmoothScalar I (f ∘ P.map) := by
  intro p a hp
  obtain ⟨φ,W,hW,hm,hφ,hx,-⟩ := P.chart_extension p a hp
  obtain ⟨F,D,ho,hd,hF,he⟩ := hf _ (P.mem p)
  refine ⟨F ∘ φ,W ∩ φ ⁻¹' D,hφ.continuousOn.isOpen_inter_preimage hW ho,⟨hm,?_⟩,
    hF.comp (hφ.mono inter_subset_left) inter_subset_right,fun q hq hD => ?_⟩
  · rw [mem_preimage,(hx p hp hm).1]
    exact hd
  · have h := (hx q hq hD.1).1
    rw [Function.comp_apply,h]
    exact he ⟨P.mem q,h ▸ hD.2⟩

/-- The tangent field with the given components in the coordinates. -/
def pull (F : Event → Event) (p : M) : TangentSpace I p := (P.etale.push p).symm (F (P.map p))

@[simp] theorem dι_pull (F : Event → Event) (p : M) : P.dι p (P.pull F p) = F (P.map p) :=
  P.etale.push_symm p _

theorem pull_dι (p : M) (v : TangentSpace I p) : P.pull (fun _ => P.dι p v) p = v :=
  P.dι_injective p (P.dι_pull _ _)

theorem eq_pull {Y : ∀ p : M, TangentSpace I p} {F : Event → Event}
    (h : ∀ p, P.dι p (Y p) = F (P.map p)) : Y = P.pull F :=
  funext fun p => P.dι_injective p ((h p).trans (P.dι_pull F p).symm)

theorem pull_smooth {F : Event → Event} (hF : ChartSmooth Ω F) : SmoothField I (P.pull F) := by
  letI := FiniteDimensional.complete ℝ E
  intro p a hp
  obtain ⟨f,U,hU,hm,hf,hx,hd⟩ := P.chart_extension p a hp
  obtain ⟨y,V,hV,hv,hy,he⟩ := hF _ (P.mem p)
  let B := {L : E →L[ℝ] Event | L.IsInvertible}
  have hb : IsOpen B := ContinuousLinearEquiv.isOpen
  have hi : ContDiffOn ℝ ∞ ContinuousLinearMap.inverse B :=
    hb.contDiffOn_iff.mpr fun _ h => ContinuousLinearMap.IsInvertible.contDiffAt_map_inverse h
  have df := hf.fderiv_of_isOpen hU (m := ∞) (by simp)
  let W := (U ∩ f ⁻¹' V) ∩ (fderiv ℝ f) ⁻¹' B
  have ho : IsOpen W := (df.continuousOn.mono inter_subset_left).isOpen_inter_preimage
    (hf.continuousOn.isOpen_inter_preimage hU hV) hb
  refine ⟨fun z => (fderiv ℝ f z).inverse (y (f z)),W,ho,⟨⟨hm,?_⟩,hd⟩,
    (hi.comp (df.mono fun _ hz => hz.1.1) inter_subset_right).clm_apply
      (hy.comp (hf.mono fun _ hz => hz.1.1) fun _ hz => hz.1.2),?_⟩
  · rw [mem_preimage,(hx p hp hm).1]
    exact hv
  · intro z hz
    obtain ⟨w,hw,rfl⟩ := (extChartAt I a).surjOn hz.1
    have hD : (fderiv ℝ f (extChartAt I a w)).IsInvertible := hz.2.2
    have h := hx w hw hz.2.1.1
    have hV' : P.map w ∈ V := h.1 ▸ hz.2.1.2
    apply hD.injective
    rw [hD.self_apply_inverse,vectorEntry_apply hw,h.2,P.dι_pull,h.1]
    exact he ⟨P.mem w,hV'⟩

/-- The coordinate fields commute. -/
theorem bracket_zero (u v : Event) (p : M) : bracket C.metric.toSmoothMetric
    (P.pull fun _ => u) (P.pull fun _ => v) p = 0 := by
  apply P.dι_injective p
  rw [map_zero]
  refine SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun l => ?_
  have hl : ChartSmooth Ω fun z => l z := .of_smooth l.contDiff
  have hd (w : Event) : D I (P.pull fun _ => w) (l ∘ P.map) = fun _ => l w := funext fun q => by
    rw [D,P.deriv hl,l.fderivWithin (P.unique _ (P.mem q)),P.dι_pull]
  have h := bracket_action C.metric.toSmoothMetric (P.pull_smooth (.const u))
    (P.pull_smooth (.const v)) (P.scalar hl) p
  have hc (w : Event) (c : ℝ) : D I (P.pull fun _ => w) (fun _ : M => c) p = 0 := by
    rw [D,mvfderiv_const,zero_apply]
  rw [operatorComm,hd,hd,hc,hc,sub_self,D,P.deriv hl,
    l.fderivWithin (P.unique _ (P.mem p))] at h
  exact h

/-- The metric `-n² dt² + h` in the coordinates. -/
def form (z : Event) : Form Event := productForm (P.n z) (P.h z)

theorem form_apply (z u v : Event) :
    P.form z u v = -(P.n z) ^ 2 * u.1 * v.1 + P.h z u.2 v.2 := productForm_apply _ _ _ _

theorem form_smooth : ChartSmooth Ω P.form :=
  (P.smooth_n.pair P.smooth_h).map Optical.NormalizedPhase.contDiff_productForm

theorem pair (p : M) (u v : TangentSpace I p) :
    g p u v = P.form (P.map p) (P.dι p u) (P.dι p v) := P.metric p u v

/-- The derivative of the lapse. -/
def dn (z : Event) : Event →L[ℝ] ℝ := fderivWithin ℝ P.n Ω z

/-- The derivative of the spatial metric. -/
def dh (z : Event) : Event →L[ℝ] Form X := fderivWithin ℝ P.h Ω z

section Pointwise

variable {z : Event} (hz : z ∈ Ω)
include hz

theorem form_deriv (u v w : Event) : fderivWithin ℝ P.form Ω z u v w =
    -(2 * P.n z * P.dn z u) * v.1 * w.1 + P.dh z u v.2 w.2 := by
  have hu := P.unique z hz
  have h₁ := ((P.form_smooth.has hz).clm_apply (hasFDerivWithinAt_const v z _)).clm_apply
    (hasFDerivWithinAt_const w z _)
  have h₂ := ((((P.smooth_n.has hz).pow 2).neg.mul_const v.1).mul_const w.1).add
    (((P.smooth_h.has hz).clm_apply (hasFDerivWithinAt_const v.2 z _)).clm_apply
      (hasFDerivWithinAt_const w.2 z _))
  have h₃ := h₁.congr_of_eventuallyEq (f₁ := fun q => -(P.n q) ^ 2 * v.1 * w.1 + P.h q v.2 w.2)
    (Eventually.of_forall fun q => (P.form_apply q v w).symm) (P.form_apply z v w).symm
  have h := DFunLike.congr_fun (hu.eq h₃ h₂) u
  simp only [_root_.add_apply,ContinuousLinearMap.flip_apply,ContinuousLinearMap.comp_apply,
    _root_.zero_apply,map_zero,zero_add,_root_.smul_apply,_root_.neg_apply,smul_eq_mul] at h
  rw [h,dn,dh]
  ring

theorem dh_eval (u : Event) (v w : X) :
    fderivWithin ℝ (fun y => P.h y v w) Ω z u = P.dh z u v w := by
  have h₁ := ((P.smooth_h.has hz).clm_apply (hasFDerivWithinAt_const v z _)).clm_apply
    (hasFDerivWithinAt_const w z _)
  rw [h₁.fderivWithin (P.unique z hz)]
  simp [dh]

theorem dh_symm (u : Event) (v w : X) : P.dh z u v w = P.dh z u w v := by
  rw [← P.dh_eval hz,← P.dh_eval hz]
  exact DFunLike.congr_fun (fderivWithin_congr (fun y hy => P.h_symm hy v w)
    (P.h_symm hz v w)) u

end Pointwise

/-- The Koszul expression `½(∂_u 𝐠(v,w) + ∂_v 𝐠(u,w) - ∂_w 𝐠(u,v))`. -/
def koszul (z u v w : Event) : ℝ :=
  (1/2:ℝ) * (P.dh z u v.2 w.2 + P.dh z v u.2 w.2 - P.dh z w u.2 v.2) -
    P.n z * (P.dn z u * v.1 * w.1 + P.dn z v * u.1 * w.1 - P.dn z w * u.1 * v.1)

theorem pair_const (p : M) (u v w : Event) :
    g p (C.metric.vectorDerivative (P.pull fun _ => v) p (P.pull (fun _ => u) p))
        (P.pull (fun _ => w) p) +
      g p (P.pull (fun _ => v) p)
        (C.metric.vectorDerivative (P.pull fun _ => w) p (P.pull (fun _ => u) p)) =
    fderivWithin ℝ P.form Ω (P.map p) u v w := by
  have hs : ChartSmooth Ω fun z => P.form z v w := (P.form_smooth.eval (.const v)).eval (.const w)
  rw [← C.metric.toSmoothMetric.pair_deriv (P.pull_smooth (.const v)) (P.pull_smooth (.const w)),
    show (fun q => g q (P.pull (fun _ => v) q) (P.pull (fun _ => w) q)) =
      (fun z => P.form z v w) ∘ P.map from funext fun q => by
        rw [P.pair,P.dι_pull,P.dι_pull,Function.comp_apply],P.deriv hs,P.dι_pull]
  have h := ((P.form_smooth.has (P.mem p)).clm_apply
    (hasFDerivWithinAt_const v _ _)).clm_apply (hasFDerivWithinAt_const w _ _)
  rw [h.fderivWithin (P.unique _ (P.mem p))]
  simp

/-- The Koszul identity for the coordinate fields. -/
theorem derivative_const (p : M) (u v w : Event) :
    g p (C.metric.vectorDerivative (P.pull fun _ => v) p (P.pull (fun _ => u) p))
      (P.pull (fun _ => w) p) = P.koszul (P.map p) u v w := by
  have hs (a b : Event) : C.metric.vectorDerivative (P.pull fun _ => b) p (P.pull (fun _ => a) p) =
      C.metric.vectorDerivative (P.pull fun _ => a) p (P.pull (fun _ => b) p) :=
    sub_eq_zero.mp (P.bracket_zero a b p)
  have h₁ := P.pair_const p u v w
  have h₂ := P.pair_const p v u w
  have h₃ := P.pair_const p w u v
  rw [P.form_deriv (P.mem p)] at h₁ h₂ h₃
  rw [hs v u] at h₂
  rw [hs w u,hs w v,C.metric.symm p (P.pull (fun _ => u) p)] at h₃
  rw [C.metric.symm p (P.pull (fun _ => v) p)] at h₁
  rw [C.metric.symm p (P.pull (fun _ => u) p)] at h₂
  rw [koszul]
  linarith

/-- The covariant derivative of a field given by its components. -/
theorem derivative_pull {F : Event → Event} (hF : ChartSmooth Ω F) (p : M)
    (v w : TangentSpace I p) : g p (C.metric.vectorDerivative (P.pull F) p v) w =
      P.form (P.map p) (fderivWithin ℝ F Ω (P.map p) (P.dι p v)) (P.dι p w) +
        P.koszul (P.map p) (P.dι p v) (F (P.map p)) (P.dι p w) := by
  have hm := P.mem p
  have hs : ChartSmooth Ω fun z => P.form z (F z) (P.dι p w) :=
    (P.form_smooth.eval hF).eval (.const _)
  have h₁ := C.metric.toSmoothMetric.pair_deriv (P.pull_smooth hF)
    (P.pull_smooth (.const (P.dι p w))) p v
  rw [show (fun q => g q (P.pull F q) (P.pull (fun _ => P.dι p w) q)) =
      (fun z => P.form z (F z) (P.dι p w)) ∘ P.map from funext fun q => by
        rw [P.pair,P.dι_pull,P.dι_pull,Function.comp_apply],P.deriv hs,P.pull_dι] at h₁
  have h₂ := ((P.form_smooth.has hm).clm_apply (hF.has hm)).clm_apply
    (hasFDerivWithinAt_const (P.dι p w) _ _)
  rw [h₂.fderivWithin (P.unique _ hm)] at h₁
  have h₃ := P.derivative_const p (P.dι p v) (P.dι p w) (F (P.map p))
  rw [P.pull_dι,show P.pull (fun _ => F (P.map p)) p = P.pull F p from rfl,
    C.metric.symm p] at h₃
  simp only [_root_.add_apply,ContinuousLinearMap.flip_apply,ContinuousLinearMap.comp_apply,
    _root_.zero_apply,map_zero,zero_add,P.form_deriv hm] at h₁
  rw [koszul] at h₃ ⊢
  rw [P.dh_symm hm (P.dι p v) (F (P.map p)).2] at h₁ ⊢
  linarith

/-- The differential of the clock. -/
theorem time_dι (p : M) (v : TangentSpace I p) : mvfderiv I t p v = (P.dι p v).1 := by
  have he : t = (fun z : Event => z.1) ∘ P.map := funext fun q => (P.clock q).symm
  have h := P.deriv (f := fun z : Event => z.1) (.of_smooth contDiff_fst) p v
  rw [fderivWithin_fst (P.unique _ (P.mem p))] at h
  exact (congrArg (fun s : M → ℝ => mvfderiv I s p v) he).trans h

/-- The unit normal is `n⁻¹ ∂_t`. -/
theorem normal_eq (p : M) : P.dι p (C.e 0 p) = ((P.n (P.map p))⁻¹,(0:X)) := by
  have hm := P.mem p
  have hn := P.n_pos hm
  have ht := P.time_dι p
  have h₀ (v : TangentSpace I p) : g p (C.e 0 p) v = -lapse I g t p * (P.dι p v).1 := by
    rw [C.e_zero,normal,map_smul,smul_apply,smul_eq_mul,C.metric.gradient_pairing,ht]
  have hs : (P.dι p (C.e 0 p)).2 = 0 := by
    by_contra hc
    have h := h₀ (P.pull (fun _ => ((0:ℝ),(P.dι p (C.e 0 p)).2)) p)
    rw [P.pair,P.dι_pull,P.form_apply] at h
    simp only [mul_zero,zero_add] at h
    exact (P.h_pos hm _ hc).ne' h
  have hl := lapse_pos (C.timelike p)
  have hc := C.clock_normal p
  rw [Setting.T,D,ht] at hc
  have ha : 0 < (P.dι p (C.e 0 p)).1 := by
    by_contra hc'
    linarith [mul_nonpos_of_nonneg_of_nonpos hl.le (not_lt.mp hc')]
  have hu := C.gram p 0 0
  rw [P.pair,P.form_apply,hs,map_zero,add_zero,if_pos rfl,sign_zero] at hu
  have hq : (P.n (P.map p) * (P.dι p (C.e 0 p)).1) ^ 2 = 1 := by linarith
  have h₁ : P.n (P.map p) * (P.dι p (C.e 0 p)).1 = 1 :=
    (pow_eq_one_iff_of_nonneg (mul_pos hn ha).le two_ne_zero).mp hq
  exact Prod.ext (eq_inv_of_mul_eq_one_right h₁) hs

theorem lapse_eq (p : M) : lapse I g t p = P.n (P.map p) := by
  have h := C.clock_normal p
  rw [Setting.T,D,P.time_dι,P.normal_eq] at h
  exact eq_of_mul_inv_eq_one h

theorem e_zero_eq : C.e 0 = P.pull fun z => ((P.n z)⁻¹,(0:X)) := P.eq_pull P.normal_eq

theorem e_succ_eq (i : Fin 3) : C.e i.succ = P.pull fun z => ((0:ℝ),P.frame i z) :=
  P.eq_pull (P.frame_eq i)

/-- The frame is orthonormal for the spatial metric. -/
theorem frame_gram (p : M) (i j : Fin 3) :
    P.h (P.map p) (P.frame i (P.map p)) (P.frame j (P.map p)) = if i = j then 1 else 0 := by
  have h := C.gram p i.succ j.succ
  rw [P.pair,P.form_apply,show P.dι p (C.e i.succ p) = _ from P.frame_eq i p,
    show P.dι p (C.e j.succ p) = _ from P.frame_eq j p] at h
  simpa only [mul_zero,zero_add,Fin.succ_inj,sign_succ] using h

/-- Expansion of a spatial vector in the frame. -/
theorem expand (p : M) (x : X) :
    x = ∑ i, P.h (P.map p) x (P.frame i (P.map p)) • P.frame i (P.map p) := by
  have h := congrArg (fun v => (P.dι p v).2) (C.decompose p (P.pull (fun _ => ((0:ℝ),x)) p))
  simp only [P.dι_pull,Fin.sum_univ_succ (n := 3),map_add,map_smul,map_sum,Prod.snd_add,
    Prod.smul_snd,P.normal_eq,smul_zero,zero_add] at h
  refine h.trans ?_
  have hi (i : Fin 3) : P.dι p (C.e i.succ p) = ((0:ℝ),P.frame i (P.map p)) := P.frame_eq i p
  rw [show (∑ i : Fin 3, (sign i.succ * g p (P.pull (fun _ => ((0:ℝ),x)) p) (C.e i.succ p)) •
      P.dι p (C.e i.succ p)) = ∑ i : Fin 3, ((0:ℝ),P.h (P.map p) x (P.frame i (P.map p)) •
        P.frame i (P.map p)) from Finset.sum_congr rfl fun i _ => by
    rw [P.pair,P.dι_pull,P.form_apply,hi,sign_succ]
    simp]
  exact Prod.snd_sum

/-- The time derivative of a function of the coordinates. -/
theorem T_eq {f : Event → ℝ} (hf : ChartSmooth Ω f) (p : M) : C.T (f ∘ P.map) p =
    (P.n (P.map p))⁻¹ * fderivWithin ℝ f Ω (P.map p) (1,0) := by
  rw [Setting.T,D,P.deriv hf,P.normal_eq,← smul_eq_mul,← map_smul]
  congr 1
  exact Prod.ext (mul_one _).symm (smul_zero _).symm

/-- The frame derivatives of a function of the coordinates. -/
theorem d_eq {f : Event → ℝ} (hf : ChartSmooth Ω f) (p : M) (i : Fin 3) :
    C.d (f ∘ P.map) p i = fderivWithin ℝ f Ω (P.map p) (0,P.frame i (P.map p)) := by
  rw [Setting.d,D,P.deriv hf,show P.dι p (C.e i.succ p) = _ from P.frame_eq i p]

end ProductChart
end Curvature.Connection.Temporal
