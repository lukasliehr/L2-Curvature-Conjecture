import Curvature.Optical.MassiveShear.Differentiation.Identify
import Curvature.Optical.MassiveShear.Differentiation.OpticalComponents
import Curvature.Optical.MassiveShear.Estimates.Split

/-!
# Uniqueness of the split of the shear

For `st:fd147-3:angular`. Two charts of one cut `P_{t,v,ω}` are related by an isometry of their
planes, which carries the graph of the closed block `𝔻₂`, the source `F_τ` and the components of
screen tensors. The shift `𝔻₂+i` is injective, so the inverse gives a unique area class. Nonempty
open sets of a chart have positive area. Hence the continuous fields X and Z of two splits of one
slab agree at every point and angle, including the two time faces.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Manifold
noncomputable section
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000

namespace Curvature.Aggregation.PrefixAngular

open Angular (Space Sphere)
open Optical
open Optical.Massive (Area Plane W₂ block₂ clifford₂)
open Optical.MassiveShear
open Optical.PhaseSlab (tau)
open Sharp (X)
open Sharp.Frame (Word)

section Isometry

variable {L₁ L₂ : Plane} (m : Passage L₁ L₂)

theorem pull_continuous {w : X → W₂} (hw : Continuous w) : Continuous (m.pull w) := by
  have h₁ : ContDiffOn ℝ 0 (fun x => w (m.map x)) univ :=
    contDiffOn_zero.mpr (hw.comp m.smooth.continuous).continuousOn
  have h₂ := carry_contDiffOn (R := m.R) (fun a j =>
    ((m.R_smooth a j).of_le zero_le).contDiffOn) h₁
  exact continuousOn_univ.mp (contDiffOn_zero.mp h₂)

/-- The isometry preserves the area seminorm. -/
theorem pull_seminorm {w : X → W₂} (hw : Continuous w) :
    eLpNorm (m.pull w) 2 L₁.area = eLpNorm w 2 L₂.area := by
  rw [← eLpNorm_comp_measurePreserving hw.aestronglyMeasurable m.preserving]
  exact eLpNorm_congr_norm_ae (.of_forall fun x => m.pull_norm x)

theorem pull_sub (f g : X → W₂) : m.pull (f - g) = m.pull f - m.pull g :=
  funext fun x => (m.frameMatrix x).carry_sub _ _

private theorem pull_memLp {w : X → W₂} (hw : Continuous w) (hm : MemLp w 2 L₂.area) :
    MemLp (m.pull w) 2 L₁.area :=
  ⟨(pull_continuous m hw).aestronglyMeasurable,(pull_seminorm m hw).trans_lt hm.2⟩

private theorem pull_dist {f g : X → W₂} (hf : Continuous f) (hg : Continuous g)
    (h₁ : MemLp f 2 L₂.area) {a : Lp W₂ 2 L₂.area} (ha : ⇑a =ᵐ[L₂.area] g)
    (h₂ : MemLp (m.pull f) 2 L₁.area) (h₃ : MemLp (m.pull g) 2 L₁.area) :
    dist (h₂.toLp (m.pull f)) (h₃.toLp (m.pull g)) = dist (h₁.toLp f) a := by
  rw [Lp.dist_def,Lp.dist_def,eLpNorm_congr_ae (h₂.coeFn_toLp.sub h₃.coeFn_toLp),
    eLpNorm_congr_ae (h₁.coeFn_toLp.sub ha),← pull_sub,pull_seminorm m (hf.sub hg)]

/-- The isometry carries the graph of the closed block. -/
theorem pull_graph {u z : X → W₂} (hu : Continuous u) (hz : Continuous z)
    (h₁ : MemLp u 2 L₂.area) (h₂ : MemLp z 2 L₂.area)
    (h : (h₁.toLp u,h₂.toLp z) ∈ (block₂.core L₂).closure.graph) :
    ((pull_memLp m hu h₁).toLp (m.pull u),(pull_memLp m hz h₂).toLp (m.pull z)) ∈
      (block₂.core L₁).closure.graph := by
  rw [← (clifford₂.closable L₂).graph_closure_eq_closure_graph] at h
  rw [← (clifford₂.closable L₁).graph_closure_eq_closure_graph]
  refine (Metric.mem_closure_iff (s := ((block₂.core L₁).graph :
    Set (Area L₁ W₂ × Area L₁ W₂)))).mpr fun δ hδ => ?_
  obtain ⟨⟨a,b⟩,hab,hd⟩ := (Metric.mem_closure_iff (s := ((block₂.core L₂).graph :
    Set (Area L₂ W₂ × Area L₂ W₂)))).mp h δ hδ
  obtain ⟨φ,hφ,hc,ha,hb⟩ := (block₂.mem_graph_core L₂).mp hab
  have h₃ : MemLp (m.pull φ) 2 L₁.area :=
    (m.pull_smooth hφ).continuous.memLp_of_hasCompactSupport (m.pull_compact hc)
  have h₄ := block₂.expr_smooth L₂ hφ
  have h₅ : MemLp (m.pull (block₂.expr L₂ φ)) 2 L₁.area :=
    (m.pull_smooth h₄).continuous.memLp_of_hasCompactSupport
      (m.pull_compact (block₂.expr_compact L₂ hc))
  have h₆ : block₂.expr L₁ (m.pull φ) = m.pull (block₂.expr L₂ φ) :=
    funext fun x => m.expr_pull x hφ
  refine ⟨(h₃.toLp _,h₅.toLp _),(block₂.mem_graph_core L₁).mpr ⟨m.pull φ,m.pull_smooth hφ,
    m.pull_compact hc,h₃.coeFn_toLp,?_⟩,?_⟩
  · rw [h₆]
    exact h₅.coeFn_toLp
  · obtain ⟨d₁,d₂⟩ := max_lt_iff.mp hd
    exact max_lt ((pull_dist m hu hφ.continuous h₁ ha (pull_memLp m hu h₁) h₃).trans_lt d₁)
      ((pull_dist m hz h₄.continuous h₂ hb (pull_memLp m hz h₂) h₅).trans_lt d₂)

private theorem toLp_shift {L : Plane} {u f : X → W₂} (h₁ : MemLp u 2 L.area)
    (h₂ : MemLp f 2 L.area) : (h₂.sub (h₁.const_smul Complex.I)).toLp (f - Complex.I • u) =
      (h₂.toLp f - Complex.I • h₁.toLp u : Area L W₂) := by
  rw [MemLp.toLp_sub h₂ (h₁.const_smul Complex.I),MemLp.toLp_const_smul]

private theorem inverse_graph {L : Plane}
    (hb : Function.Bijective (block₂.M L (clifford₂.closable L))) (z : Area L W₂) :
    (block₂.B L (clifford₂.closable L) hb z,z) ∈
      (Massive.shift (block₂.core L).closure Complex.I).graph :=
  block₂.M_B _ _ _ z

private theorem solution_graph {L : Plane}
    {hb : Function.Bijective (block₂.M L (clifford₂.closable L))} {a z : Area L W₂}
    (h : a = block₂.B L (clifford₂.closable L) hb z) :
    (a,z - Complex.I • a) ∈ (block₂.core L).closure.graph := by
  have h₁ := inverse_graph hb z
  rw [← h] at h₁
  have h₂ := mem_shift.mp h₁
  exact h₂

private theorem graph_solution {L : Plane}
    {hb : Function.Bijective (block₂.M L (clifford₂.closable L))} {a z : Area L W₂}
    (h : (a,z - Complex.I • a) ∈ (block₂.core L).closure.graph) :
    a = block₂.B L (clifford₂.closable L) hb z := by
  have h₁ : (a,z) ∈ (Massive.shift (block₂.core L).closure Complex.I).graph := mem_shift.mpr h
  have h₂ : (a,z) ∈ (block₂.M L (clifford₂.closable L)).graph := h₁
  obtain ⟨w,hw,he⟩ := (LinearPMap.mem_graph_iff _).mp h₂
  exact hw.symm.trans ((block₂.B_M L (clifford₂.closable L) hb w).symm.trans
    (congrArg (block₂.B L (clifford₂.closable L) hb) he))

/-- **The inverse gives a unique class.** Continuous solutions of the shifted equation in two
planes with corresponding sources correspond to each other. -/
theorem pull_solution {u f u' f' : X → W₂} (hu : Continuous u) (hf : Continuous f)
    (hu' : Continuous u') (h₁ : MemLp u 2 L₂.area) (h₂ : MemLp f 2 L₂.area)
    (h₃ : MemLp u' 2 L₁.area) (h₄ : MemLp f' 2 L₁.area) (hf' : m.pull f = f')
    {hb : Function.Bijective (block₂.M L₂ (clifford₂.closable L₂))}
    {hb' : Function.Bijective (block₂.M L₁ (clifford₂.closable L₁))}
    (h : h₁.toLp u = block₂.B L₂ (clifford₂.closable L₂) hb (h₂.toLp f))
    (h' : h₃.toLp u' = block₂.B L₁ (clifford₂.closable L₁) hb' (h₄.toLp f')) :
    u' = m.pull u := by
  subst hf'
  have h₅ := h₂.sub (h₁.const_smul Complex.I)
  have hz := hf.sub (hu.const_smul Complex.I)
  have h₆ : (h₁.toLp u,h₅.toLp (f - Complex.I • u)) ∈ (block₂.core L₂).closure.graph := by
    rw [toLp_shift h₁ h₂]
    exact solution_graph h
  have h₇ := pull_graph m hu hz h₁ h₅ h₆
  have h₈ : MemLp (m.pull u) 2 L₁.area := pull_memLp m hu h₁
  have h₉ : m.pull (f - Complex.I • u) = m.pull f - Complex.I • m.pull u := by
    rw [pull_sub]
    exact congrArg (m.pull f - ·) (funext fun x => (m.frameMatrix x).carry_smul Complex.I _)
  have e₁ : (pull_memLp m hz h₅).toLp (m.pull (f - Complex.I • u)) =
      (h₄.toLp (m.pull f) - Complex.I • h₈.toLp (m.pull u) : Area L₁ W₂) :=
    (MemLp.toLp_congr _ (h₄.sub (h₈.const_smul Complex.I))
      (.of_forall fun x => congrFun h₉ x)).trans (toLp_shift h₈ h₄)
  rw [e₁] at h₇
  have e₃ : h₃.toLp u' = h₈.toLp (m.pull u) := h'.trans (graph_solution h₇).symm
  have e₄ := h₈.coeFn_toLp
  rw [← e₃] at e₄
  exact Measure.eq_of_ae_eq (h₃.coeFn_toLp.symm.trans e₄) hu' (pull_continuous m hu)

end Isometry

section Charts

variable {S : ℝ} {G : Geometry S} {t : ℝ} {θ : Sphere} {C₁ C₂ : Sheet G t θ}
    {T₂ T₂' : ℝ × Space → (ℝ × Space) [×2]→L[ℝ] ℝ} {T₁ T₁' : ℝ × Space → (ℝ × Space) [×1]→L[ℝ] ℝ}

/-- The components of the source in a chart are continuous. -/
theorem source_continuous (C : Sheet G t θ)
    (hτ : ContDiffOn ℝ ∞ (fun p => tau G.phase p θ) (ClosedData.cylinder 0 S Space)) :
    Continuous C.source := by
  have h₁ : ContDiff ℝ ∞ fun y => tau G.phase (C.Φ y) θ :=
    contDiffOn_univ.mp (hτ.comp C.Φ_smooth.contDiffOn fun y _ => C.mem y)
  refine (WithLp.prod_continuous_toLp 2 _ _).comp (continuous_const.prodMk
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun a => ?_)))
  exact Complex.continuous_ofReal.comp (continuous_const.mul
    ((h₁.continuous_fderiv (by simp)).clm_apply (C.L.regular a).continuous))

/-- The components of continuous tensors in a chart are continuous. -/
theorem skew_continuous (C : Sheet G t θ) (h₂ : Continuous fun y => T₂ (C.Φ y))
    (h₁ : Continuous fun y => T₁ (C.Φ y)) : Continuous (C.skew T₂ T₁) := by
  have h {T₂ : ℝ × Space → (ℝ × Space) [×2]→L[ℝ] ℝ} {T₁ : ℝ × Space → (ℝ × Space) [×1]→L[ℝ] ℝ}
      (h₂ : Continuous fun y => T₂ (C.Φ y)) (h₁ : Continuous fun y => T₁ (C.Φ y)) :
      Continuous (C.tensors T₂ T₁) := by
    rw [C.tensors_eq]
    refine continuousOn_univ.mp (contDiffOn_zero.mp (fibreOf_contDiffOn (fun w => ?_) fun i => ?_))
    · exact contDiffOn_zero.mpr (Complex.continuous_ofReal.comp
        (h₂.eval (continuous_pi fun i => (C.E_smooth (w i)).continuous))).continuousOn
    · exact contDiffOn_zero.mpr (Complex.continuous_ofReal.comp
        (h₁.eval (continuous_pi fun j => (C.E_smooth (![i] j)).continuous))).continuousOn
  rw [C.skew_eq]
  exact (h h₂ continuous_const).sub ((h continuous_const h₁).const_smul Complex.I)

/-- Two solutions of the shifted equation in two charts of one cut have the same components. -/
theorem inverse_skew (m : Passage C₁.L C₂.L) (hm : ∀ z, C₂.κ (m.map z) = C₁.κ z)
    (hτ : ContDiffOn ℝ ∞ (fun p => tau G.phase p θ) (ClosedData.cylinder 0 S Space))
    (h : C₁.Inverse T₂ T₁) (h' : C₂.Inverse T₂' T₁')
    (hU : ∀ z, AngularGeometry.pull (G.phase.proj (C₁.Φ z) θ) (T₂' (C₁.Φ z)) = T₂' (C₁.Φ z))
    (hs : ∀ z, (G.phase.jet (C₁.Φ z) θ).stf (T₂' (C₁.Φ z)) = T₂' (C₁.Φ z))
    (hc : Continuous (C₁.skew T₂ T₁)) (hc' : Continuous (C₂.skew T₂' T₁')) :
    C₁.skew T₂ T₁ = C₁.skew T₂' T₁' :=
  (pull_solution m hc' (source_continuous C₂ hτ) hc h'.value h'.source h.value h.source
    (Sheet.pull_source hτ m hm) h'.solution h.solution).trans
      (Sheet.skew_passage m hm hU hs).symm

/-- A chart of the whole cut is related to the optical chart by an isometry of the planes. -/
theorem exists_passage (P : Patch) (h : G.Exterior) (hc : G.Coordinates) {v : ℝ} {ϑ : X}
    (hϑ : ϑ ∈ P.W) (C : Sheet G t (P.ang ϑ)) (hC : C.Covers v) :
    ∃ m : Passage C.L (h.sheet P hc C.time v hϑ).L,
      ∀ z, (h.sheet P hc C.time v hϑ).κ (m.map z) = C.κ z := by
  let φ : X → X := fun z => (G.mapA P (t,C.κ z,ϑ)).2
  have h₁ (z : X) : G.mapA P (t,C.κ z,ϑ) = (v,φ z) := by
    refine Prod.ext ?_ rfl
    rw [G.mapA_fst]
    exact hC.mapsTo (mem_univ z)
  have h₂ (z : X) : G.invA P (t,(v,φ z),ϑ) = C.κ z := by
    rw [← h₁,hc.inv_map P C.time]
  have h₃ : ContDiff ℝ ∞ φ := by
    obtain ⟨e,he⟩ := hc.chart P C.time ϑ
    have h₄ : φ = fun z => (e (C.κ z)).2 := funext fun z => (congrArg Prod.snd (he _)).symm
    rw [h₄]
    exact contDiff_snd.comp (e.contMDiff.contDiff.comp C.smooth)
  have h₄ : Function.Bijective φ := by
    refine ⟨fun a b he => hC.injOn (mem_univ a) (mem_univ b) ?_,fun y => ?_⟩
    · rw [← h₂ a,← h₂ b,he]
    · have h₅ : G.phase.u (t,G.invA P (t,(v,y),ϑ),P.ang ϑ) = v := by
        have h₆ := congrArg Prod.fst (hc.map_inv P C.time (v,y) ϑ)
        rwa [G.mapA_fst] at h₆
      obtain ⟨z,-,hz⟩ := hC.surjOn (a := G.invA P (t,(v,y),ϑ)) h₅
      refine ⟨z,?_⟩
      change (G.mapA P (t,C.κ z,ϑ)).2 = y
      rw [hz,hc.map_inv P C.time]
  exact ⟨Sheet.passage (C₁ := C) (C₂ := h.sheet P hc C.time v hϑ) φ h₃ h₄ h₂,h₂⟩

/-- Two charts of one whole cut are related by an isometry of their planes. -/
theorem exists_change (h : G.Exterior) (hc : G.Coordinates) {v : ℝ} (hC : C₁.Covers v)
    (hC' : C₂.Covers v) : ∃ m : Passage C₁.L C₂.L, ∀ z, C₂.κ (m.map z) = C₁.κ z := by
  obtain ⟨P,hθ,hK⟩ := Patch.exists θ
  obtain ⟨ϑ,hϑ,rfl⟩ : ∃ ϑ ∈ P.W, P.ang ϑ = θ :=
    ⟨P.ψ θ,P.subset (mem_of_mem_nhds hK),P.ψ.left_inv hθ⟩
  obtain ⟨m,hm⟩ := exists_passage P h hc hϑ C₁ hC
  obtain ⟨m',hm'⟩ := exists_passage P h hc hϑ C₂ hC'
  have h₁ (z : X) : C₂.κ (m'.map.symm (m.map z)) = C₁.κ z := by
    rw [← hm',m'.map.apply_symm_apply]
    exact hm z
  exact ⟨Sheet.passage (fun z => m'.map.symm (m.map z)) (m'.smooth_symm.comp m.smooth)
    (m'.map.symm.bijective.comp m.map.bijective) h₁,h₁⟩

/-- The components of a pair of screen tensors determine it. -/
theorem skewPair_injective (C : Sheet G t θ) (y : X) {U U' : (ℝ × Space) [×2]→L[ℝ] ℝ}
    {V V' : (ℝ × Space) [×1]→L[ℝ] ℝ}
    (hU : AngularGeometry.pull (G.phase.proj (C.Φ y) θ) U = U)
    (hU' : AngularGeometry.pull (G.phase.proj (C.Φ y) θ) U' = U')
    (hs : (G.phase.jet (C.Φ y) θ).stf U = U) (hs' : (G.phase.jet (C.Φ y) θ).stf U' = U')
    (hV : AngularGeometry.pull (G.phase.proj (C.Φ y) θ) V = V)
    (hV' : AngularGeometry.pull (G.phase.proj (C.Φ y) θ) V' = V')
    (h : C.skewPair U V y = C.skewPair U' V' y) : U = U' ∧ V = V' := by
  have h₀ : (G.phase.jet (C.Φ y) θ).stf (0 : (ℝ × Space) [×2]→L[ℝ] ℝ) = 0 := by
    simpa using AngularGeometry.Jet.stf_sub (j := G.phase.jet (C.Φ y) θ) 0 0
  have hp {T : (ℝ × Space) [×2]→L[ℝ] ℝ} (hT : AngularGeometry.pull (G.phase.proj (C.Φ y) θ) T = T) :
      AngularGeometry.pull (G.phase.proj (C.Φ y) θ) (-T) = -T := by
    ext Y
    exact congrArg Neg.neg (DFunLike.congr_fun hT Y)
  have hn {T : (ℝ × Space) [×2]→L[ℝ] ℝ} (hT : (G.phase.jet (C.Φ y) θ).stf T = T) :
      (G.phase.jet (C.Φ y) θ).stf (-T) = -T := by
    rw [← zero_sub,AngularGeometry.Jet.stf_sub,h₀,hT]
  have h₁ := congrArg (Complex.I • ·) h
  simp only [C.smul_skewPair] at h₁
  obtain ⟨h₂,h₃⟩ := C.imagePair_injective y (hp hU) (hp hU') (hn hs) (hn hs') hV hV' h₁
  exact ⟨neg_injective h₂,h₃⟩

end Charts

section Slab

variable {S : ℝ} {G : Geometry S} {U U' : ℝ × Space → Sphere → (ℝ × Space) [×2]→L[ℝ] ℝ}
    {Z Z' : ℝ × Space → Sphere → (ℝ × Space) [×1]→L[ℝ] ℝ}

/-- The fields of a split are continuous on every cut. -/
theorem split_continuous (H : G.ShearSplit U Z) {t : ℝ} {θ : Sphere} (C : Sheet G t θ) :
    Continuous (C.skew (fun p => U p θ) fun p => Z p θ) := by
  obtain ⟨h₁,h₂⟩ := H.regular (chartAt X θ) (IsManifold.chart_mem_maximalAtlas θ)
  have h₃ : (chartAt X θ).symm (chartAt X θ θ) = θ :=
    (chartAt X θ).left_inv (mem_chart_source X θ)
  have h₄ : Continuous fun y : X => (t,C.κ y,chartAt X θ θ) :=
    continuous_const.prodMk (C.smooth.continuous.prodMk continuous_const)
  have h₅ (y : X) : (t,C.κ y,chartAt X θ θ) ∈
      Icc 0 S ×ˢ ((univ : Set Space) ×ˢ (chartAt X θ).target) :=
    ⟨C.time,mem_univ _,mem_chart_target X θ⟩
  refine skew_continuous C ?_ ?_
  · refine (h₁.cont.comp_continuous h₄ h₅).congr fun y => ?_
    change U (t,C.κ y) ((chartAt X θ).symm (chartAt X θ θ)) = U (t,C.κ y) θ
    rw [h₃]
  · refine (h₂.cont.comp_continuous h₄ h₅).congr fun y => ?_
    change Z (t,C.κ y) ((chartAt X θ).symm (chartAt X θ θ)) = Z (t,C.κ y) θ
    rw [h₃]

/-- **The continuous fields of the split are unique.** Two splits of one slab agree at every point
and angle, including the two time faces. -/
theorem shearSplit_unique (h : G.Exterior) (hc : G.Coordinates) (H : G.ShearSplit U Z)
    (H' : G.ShearSplit U' Z') {p : ℝ × Space} (hp : p.1 ∈ Icc 0 S) (θ : Sphere) :
    U p θ = U' p θ ∧ Z p θ = Z' p θ := by
  obtain ⟨t,x⟩ := p
  obtain ⟨C,hC,hI⟩ := H.inverse t hp (G.phase.u (t,x,θ)) θ
  obtain ⟨C',hC',hI'⟩ := H'.inverse t hp (G.phase.u (t,x,θ)) θ
  obtain ⟨m,hm⟩ := exists_change h hc hC hC'
  have h₁ := inverse_skew m hm (h.tau_contDiffOn hc θ) hI hI' (fun z => H'.screen₂ _ C.time θ)
    (fun z => H'.traceFree _ C.time θ) (split_continuous H C) (split_continuous H' C')
  obtain ⟨y,-,rfl⟩ := hC.surjOn (a := x) rfl
  exact skewPair_injective C y (H.screen₂ _ hp θ) (H'.screen₂ _ hp θ) (H.traceFree _ hp θ)
    (H'.traceFree _ hp θ) (H.screen₁ _ hp θ) (H'.screen₁ _ hp θ) (congrFun h₁ y)

end Slab

end Curvature.Aggregation.PrefixAngular
