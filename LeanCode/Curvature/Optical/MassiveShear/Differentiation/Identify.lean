import Curvature.Optical.MassiveShear.Differentiation.ChartSolution
import Curvature.Optical.MassiveShear.Differentiation.SourceChart

/-!
# The chart solutions represent the class `U`

For `st:a19-massive-shear:differentiation`. A smooth square integrable section with a square
integrable block expression lies in the domain of the closed block. Hence the weighted solution of
an optical chart, carried to the parallel chart, is the continuous representative of
`U = (D+i)^{-1}F_τ`, and `F_τ` belongs to the area `L²` of every cut.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Optical.MassiveShear

open Angular (Sphere)
open Differentiation (region Weighted)
open Heat.Parameter (Time)
open Massive (Area Plane W₂ block₂ clifford₂)
open Massive.Graph (Solves localClass_smooth)
open Sharp (X)

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000

section Slices

variable {J Q W : Type} [TopologicalSpace J] [CompactSpace J] [NormedAddCommGroup Q]
    [NormedSpace ℝ Q] [NormedAddCommGroup W] [InnerProductSpace ℂ W] {O : Set Q}
    {u : Q × X → C(J,W)}

/-- The functions of a weighted family are smooth on the plane. -/
theorem weighted_slice (hu : Weighted O u) {q : Q} (hq : q ∈ O) (t : J) :
    ContDiff ℝ ∞ fun y => u (q,y) t := by
  have h₁ : ContDiffOn ℝ ∞ (fun y : X => u (q,y)) univ :=
    hu.smooth.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun y _ => ⟨hq,mem_univ _⟩
  exact (ContinuousMap.evalCLM ℝ t).contDiff.comp (contDiffOn_univ.mp h₁)

/-- The functions of a weighted family are square integrable. -/
theorem weighted_memLp (hu : Weighted O u) {q : Q} (hq : q ∈ O) (t : J) :
    MemLp (fun y => u (q,y) t) 2 volume := by
  obtain ⟨C,hC⟩ := hu.bounds hq
  refine (hC t).1.mono (weighted_slice hu hq t).continuous.aestronglyMeasurable
    (.of_forall fun y => ?_)
  rw [norm_smul,Real.norm_of_nonneg (weight_pos y).le]
  exact le_mul_of_one_le_left (norm_nonneg _) (one_le_weight y)

end Slices

theorem Pinned.memLp {L : Plane} {c : ℝ} (h : Pinned L c) {E : Type*} [NormedAddCommGroup E]
    {f : X → E} (hf : MemLp f 2 volume) : MemLp f 2 L.area :=
  (hf.smul_measure ENNReal.ofReal_ne_top).mono_measure h.area_le

namespace Passage

variable {L₁ L₂ : Plane} (m : Passage L₁ L₂) {w : X → W₂}

theorem pull_memLp (hw : ContDiff ℝ ∞ w) (hm : MemLp w 2 L₂.area) :
    MemLp (m.pull w) 2 L₁.area :=
  (hm.comp_measurePreserving m.preserving).congr_norm
    (m.pull_smooth hw).continuous.aestronglyMeasurable (.of_forall fun x => (m.pull_norm x).symm)

/-- The shifted expression is carried by the change of charts. -/
theorem shifted_pull (hw : ContDiff ℝ ∞ w) (x : X) :
    shifted L₁ (m.pull w) x = m.pull (shifted L₂ w) x := by
  change block₂.expr L₁ (m.pull w) x + Complex.I • carry (m.R x) (w (m.map x)) =
    carry (m.R x) (block₂.expr L₂ w (m.map x) + Complex.I • w (m.map x))
  rw [m.expr_pull x hw,(m.frameMatrix x).carry_add,(m.frameMatrix x).carry_smul]

end Passage

namespace Prepared

variable {K : ℝ} {T : Thresholds K} {prof : Heat.Profiles} {S h η : ℝ}
    (D : Prepared K T prof S h η) (v : ℝ) (θ : Sphere) (t : Time S)

/-- A smooth square integrable section with a square integrable block expression lies in the domain
of the closed block. -/
theorem smooth_graph {w z : X → W₂} (hw : ContDiff ℝ ∞ w) (hm : MemLp w 2 (D.cut v θ t).area)
    (hz : MemLp z 2 (D.cut v θ t).area) (he : ∀ y, block₂.expr (D.cut v θ t) w y = z y) :
    (hm.toLp w,hz.toLp z) ∈ (block₂.core (D.cut v θ t)).closure.graph := by
  obtain ⟨M,hM⟩ := T.second (D.plane v θ t) D.small_c
  refine (hM.graph.maximal _ _).mp ?_
  have h₁ : ⇑(hz.toLp z) =ᵐ[(D.cut v θ t).area] block₂.expr (D.cut v θ t) w :=
    hz.coeFn_toLp.trans (.of_forall fun y => (he y).symm)
  rw [Solves,localClass_smooth hw hm.coeFn_toLp,block₂.weakExpr_smooth _ hw,
    localClass_smooth (block₂.expr_smooth _ hw) h₁]

/-- A smooth square integrable solution of the shifted equation represents `U`. -/
theorem represents_of_smooth {w : X → W₂} (hw : ContDiff ℝ ∞ w)
    (hm : MemLp w 2 (D.cut v θ t).area)
    (hs : MemLp (fun y => D.source v θ (t.val,y)) 2 (D.cut v θ t).area)
    (he : ∀ y, shifted (D.cut v θ t) w y = D.source v θ (t.val,y)) : D.Represents v θ t w := by
  refine ⟨hs,hw.continuous,?_⟩
  have h₁ : hm.toLp w = D.solution v θ t := by
    refine D.inverse_unique v θ (mem_shift.mpr ?_)
    have h₂ := D.smooth_graph v θ t hw hm (hs.sub (hm.const_smul Complex.I)) fun y =>
      eq_sub_of_add_eq (he y)
    have h₃ : ((hs.sub (hm.const_smul Complex.I)).toLp _ : Area (D.cut v θ t) W₂) =
        D.sourceClass v θ t - Complex.I • (hm.toLp w : Area (D.cut v θ t) W₂) := by
      rw [sourceClass,dif_pos hs]
      rfl
    rwa [h₃] at h₂
  rw [← h₁]
  exact hm.coeFn_toLp

variable (P : Patch) {ϑ : X} (hϑ : ϑ ∈ P.W)

theorem pinned : ∃ c : ℝ, ∀ (t : Time S) v ϑ (hϑ : ϑ ∈ P.W),
    Pinned (D.exterior.plane P D.coordinates t.property v hϑ) c := by
  obtain ⟨c,h₁,hr⟩ := D.exterior.gamma_range P D.coordinates
  exact ⟨c,fun t v ϑ hϑ => ⟨h₁,fun y w => hr _ (Geometry.point_mem P t.property v hϑ y) w⟩⟩

/-- The source is square integrable in the optical chart. -/
theorem source_volume (hk : ϑ ∈ P.K) :
    ContDiff ℝ ∞ (fun y => D.labels P (D.sourceA P) (t.val,(v,y),ϑ)) ∧
      MemLp (fun y => D.labels P (D.sourceA P) (t.val,(v,y),ϑ)) 2 volume := by
  have hd := D.coordinates.pull P D.exterior (D.exterior.sourceA P D.coordinates)
  have h₁ : ContDiff ℝ ∞ (fun y => D.labels P (D.sourceA P) (t.val,(v,y),ϑ)) :=
    contDiffOn_univ.mp (hd.smooth.comp ((contDiff_const (c := t.val)).prodMk
      (((contDiff_const (c := v)).prodMk contDiff_id).prodMk (contDiff_const (c := ϑ)))).contDiffOn
        fun y _ => ⟨t.property,mem_univ _,P.subset hk⟩)
  refine ⟨h₁,?_⟩
  obtain ⟨C,h₀,hC⟩ := hd.bound 0 |v|
  refine (Differentiation.weight_memLp.const_smul C).mono h₁.continuous.aestronglyMeasurable
    (.of_forall fun y => ?_)
  have h₂ := hC t.val t.property (v,y) le_rfl ϑ hk
  rw [norm_iteratedFDeriv_zero] at h₂
  refine h₂.trans ?_
  rw [Pi.smul_apply,smul_eq_mul,Real.norm_of_nonneg
    (mul_nonneg h₀ (Real.rpow_nonneg (weight_pos y).le _))]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
    (one_le_weight y) (by norm_num)) h₀

/-- The source `F_τ` belongs to the area `L²` of the cuts over a patch. -/
theorem source_patch (hk : ϑ ∈ P.K) : MemLp (fun y => D.source v (P.ang ϑ) (t.val,y)) 2
    (D.cut v (P.ang ϑ) t).area := by
  obtain ⟨c,hc⟩ := D.pinned P
  obtain ⟨h₁,h₂⟩ := D.source_volume v t P hk
  have h₃ := (D.passage v t P (P.subset hk)).pull_memLp h₁
    ((hc t v ϑ (P.subset hk)).memLp h₂)
  rwa [D.pull_optical_source v t P (P.subset hk)] at h₃

/-- The source `F_τ` belongs to the area `L²` of every cut. -/
theorem source_memLp :
    MemLp (fun y => D.source v θ (t.val,y)) 2 (D.cut v θ t).area := by
  obtain ⟨P,hθ,hK⟩ := Patch.exists θ
  have h₁ : P.ang (P.ψ θ) = θ := P.ψ.left_inv hθ
  have h₂ := D.source_patch v t P (mem_of_mem_nhds hK)
  rwa [h₁] at h₂

/-- The weighted solution of the optical chart represents `U` in the parallel chart. -/
theorem represents_chart {V : ℝ} {u : (ℝ × X) × X → C(Icc 0 S,W₂)}
    (hu : Weighted (region (D.box P.toWindow) V) u)
    (he : ∀ (t : Icc 0 S) v ϑ (hϑ : ϑ ∈ P.W), |v| < V → ϑ ∈ interior P.K → ∀ y,
      shifted (D.exterior.plane P D.coordinates t.2 v hϑ) (fun y => u ((v,ϑ),y) t) y =
        D.labels P (D.sourceA P) (t,(v,y),ϑ)) (hv : |v| < V) (hk : ϑ ∈ interior P.K) :
    D.Represents v (P.ang ϑ) t ((D.passage v t P hϑ).pull fun y => u ((v,ϑ),y) t) := by
  obtain ⟨c,hc⟩ := D.pinned P
  have hq : (v,ϑ) ∈ region (D.box P.toWindow) V := ⟨hv,hk⟩
  have h₁ := weighted_slice hu hq t
  have h₂ := weighted_memLp hu hq t
  refine D.represents_of_smooth v (P.ang ϑ) t ((D.passage v t P hϑ).pull_smooth h₁)
    ((D.passage v t P hϑ).pull_memLp h₁ ((hc t v ϑ hϑ).memLp h₂))
    (D.source_memLp v (P.ang ϑ) t) fun y => ?_
  rw [(D.passage v t P hϑ).shifted_pull h₁,funext (he t v ϑ hϑ hv hk)]
  exact congrFun (D.pull_optical_source v t P hϑ) y

end Prepared

end Curvature.Optical.MassiveShear
