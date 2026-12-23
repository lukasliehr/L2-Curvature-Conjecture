import Curvature.Connection.Temporal.Continuity.Proof
import Curvature.Coulomb.TimeRecord.Rates
import Curvature.LowReference.LeafMeasure

/-!
# The paths of the temporal connection

For `st:fd198-1:time-record`. The labels are a normal product of the connection setting, and the
hypotheses of the record are the input paths of the proposition on the time-continuous norms of the
temporal connection. The full skew matrix `A₀` and its derivatives are linear images of the
independent entries, so the output paths restrict to these entries.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Manifold Matrix Topology Matrix.Norms.Frobenius
open scoped Curvature.Coulomb
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Coulomb.TimeRecord

open Bel (ChartPoint ChartSmooth)
open Connection.Temporal (NormalProduct array_path hPath_iff interPath_iff)
open Connection.Temporal.Continuity (InputPaths Outputs Pointwise accelArray frameD gradients
  identityArray inverseArray inverseLapse lapseArray normalD slices spaceArray timeEntries)
open Coulomb (Mat₃)
open Coulomb.Window (LpPath SobolevPath)
open Harmonic (X)
open LowReference (ClassB ClassH arrayField slabChart slice_smooth smooth_iff smooth_time
  spaceGradient spaceGradient_congr time_component timeDerivative timeDerivative_eq window)
open Optical.Lapse (Framed slab)
open Strategy (Pair)
open Strategy.NormalGraph (metricArray)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "dotₜ" => Curvature.Connection.Temporal.dot

/-! ### Linear maps between the arrays -/

/-- The skew matrix with given independent entries. -/
def skewExtension : EuclideanSpace ℝ Pair →L[ℝ] EuclideanSpace ℝ (Fin 4 × Fin 4) :=
  LinearMap.toContinuousLinearMap
  { toFun := fun w => WithLp.toLp 2 fun k => if h : k.1 < k.2 then w ⟨k,h⟩ else
      if h : k.2 < k.1 then -w ⟨(k.2,k.1),h⟩ else 0
    map_add' := fun u v => by
      ext k
      simp only [PiLp.add_apply]
      split_ifs <;> ring
    map_smul' := fun c u => by
      ext k
      simp only [PiLp.smul_apply,smul_eq_mul,RingHom.id_apply]
      split_ifs <;> ring }

theorem skewExtension_apply (w : EuclideanSpace ℝ Pair) (k : Fin 4 × Fin 4) :
    skewExtension w k = if h : k.1 < k.2 then w ⟨k,h⟩ else
      if h : k.2 < k.1 then -w ⟨(k.2,k.1),h⟩ else 0 := rfl

/-- The entries of a matrix as an array. -/
def matrixArray : Mat₃ →L[ℝ] EuclideanSpace ℝ (Fin 3 × Fin 3) := LinearMap.toContinuousLinearMap
  { toFun := fun M => WithLp.toLp 2 fun k => M k.1 k.2
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

/-- A number as an array. -/
def unitArray : ℝ →L[ℝ] EuclideanSpace ℝ Unit := LinearMap.toContinuousLinearMap
  { toFun := fun c => WithLp.toLp 2 fun _ => c
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

/-- The derivative within the slab of a field that agrees there with a smooth one. -/
theorem dot_eq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {a : ℝ} (ha : 0 < a)
    {f g : ChartPoint → V} (hf : ChartSmooth (window 0 a) f) (he : EqOn g f (slab a))
    {z : ChartPoint} (hz : z ∈ slab a) : dotₜ (slab a) g z = timeDerivative 0 a f z := by
  rw [timeDerivative_eq ha hf hz,Connection.Temporal.dot,fderivWithin_congr he (he hz)]
  rfl

section Product

variable {a : ℝ} {B : Framed a} (hm : B.Maximal) (hv : B.Vacuum) (hc : B.Coulomb)

/-- The framed labels as a normal product of the connection setting. -/
def normalLabels : NormalProduct (Framed.setting hm) 0 a where
  le := B.length.le
  Ω := slab a
  domain := .inl ⟨B.length,rfl⟩
  chart := slabChart hm
  vacuum := Framed.setting_vacuum (hm := hm) hv
  coulomb := (Framed.setting_coulomb (hm := hm)).mpr hc

/-- The entries of the chart are the lowered entries of the framed labels. -/
theorem labels_entry (μ α β : Fin 4) {z : ChartPoint} (hz : z ∈ slab a) :
    (normalLabels hm hv hc).chart.entry μ α β z = B.conn μ α β z := by
  have h := (slabChart hm).entry_eq μ α β (B.over z)
  rw [Framed.setting_conn] at h
  have he : (slabChart hm).map (B.over z) = z := B.incl_over hz
  rw [he,B.incl_over hz] at h
  exact h.symm

theorem time_extension {z : ChartPoint} (hz : z ∈ slab a) :
    timeEntries (normalLabels hm hv hc) z = skewExtension (arrayField B.pairs₀ z) := by
  refine PiLp.ext fun k => ?_
  change (normalLabels hm hv hc).chart.entry 0 k.1 k.2 z = _
  rw [labels_entry hm hv hc _ _ _ hz,skewExtension_apply]
  obtain ⟨α,β⟩ := k
  dsimp only
  rcases lt_trichotomy α β with hl | rfl | hl
  · rw [dif_pos hl]
    rfl
  · rw [dif_neg (lt_irrefl _),dif_neg (lt_irrefl _),B.conn_diag hz]
  · rw [dif_neg hl.not_gt,dif_pos hl,B.conn_skew hz]
    rfl

theorem space_entry {z : ChartPoint} (hz : z ∈ slab a) :
    spaceArray (normalLabels hm hv hc) z =
      arrayField (fun k : Fin 3 × Fin 4 × Fin 4 => B.conn k.1.succ k.2.1 k.2.2) z :=
  PiLp.ext fun _ => labels_entry hm hv hc _ _ _ hz

theorem accel_label {z : ChartPoint} (hz : z ∈ slab a) :
    accelArray (normalLabels hm hv hc) z = arrayField (logSlope B) z := by
  refine PiLp.ext fun i => ?_
  change fderivWithin ℝ (fun y => Real.log (B.n y)) (slab a) z (0,(B.e i.succ z).2) = _
  rw [← B.e_succ hz i]
  rfl

theorem slope_smooth (i : Fin 3) : ContDiffOn ℝ ∞ (logSlope B i) (slab a) :=
  B.full_smooth (U := fun _ : Unit => fun y => Real.log (B.n y))
    (fun _ => B.smooth_n.smoothOn.log fun _ hz => (B.n_pos hz).ne') (i.succ,())

variable {Λ ν : ℝ} (h : TimeInput B Λ ν)
include h

theorem labels_pointwise : Pointwise (normalLabels hm hv hc) Λ ν where
  ratio := h.one_le
  pos := h.pos
  le_one := by
    have hz : ((0:ℝ),(0:X)) ∈ slab a := ⟨left_mem_Icc.mpr B.length.le,mem_univ _⟩
    exact (h.lapse _ hz).1.trans (h.lapse _ hz).2
  elliptic r hr x v := h.comparison (r,x) ⟨hr,mem_univ _⟩ v
  lapse r hr x := h.lapse (r,x) ⟨hr,mem_univ _⟩
  tail r hr := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h.tail r hr) (fun _ => zero_le) fun R => eLpNorm_mono fun x => le_of_eq ?_
    have he : Connection.Temporal.Continuity.metricArray (normalLabels hm hv hc) (r,x) -
        identityArray = matrixArray (metricArray B r x - 1) := by
      refine PiLp.ext fun k => ?_
      change B.g (r,x) _ _ - (if k.1 = k.2 then (1:ℝ) else 0) = metricArray B r x k.1 k.2 -
        (1 : Mat₃) k.1 k.2
      rw [Matrix.one_apply]
      rfl
    rw [he,EuclideanSpace.norm_eq,Matrix.frobenius_norm_def,Real.sqrt_eq_rpow,
      Fintype.sum_prod_type]
    simp only [Real.rpow_two]
    rfl

theorem labels_input : InputPaths (normalLabels hm hv hc) := by
  have ha := B.length
  have hM : ClassB 0 a (Connection.Temporal.Continuity.metricArray (normalLabels hm hv hc)) :=
    ClassB.array_iff.mpr fun k : Fin 3 × Fin 3 => h.metric_entry k.1 k.2
  have hE : ClassB 0 a (Connection.Temporal.Continuity.frameArray (normalLabels hm hv hc)) :=
    ClassB.array_iff.mpr fun k : Fin 3 × Fin 3 => h.frame_entry k.2 k.1
  have hA : ClassH 0 a (arrayField fun k : Fin 3 × Fin 4 × Fin 4 =>
      B.conn k.1.succ k.2.1 k.2.2) := ClassH.array_iff.mpr fun k => h.conn_class _ _ _
  have hS : ChartSmooth (window 0 a) (arrayField (logSlope B)) := array_smooth ha slope_smooth
  have hT : ChartSmooth (window 0 a) (arrayField B.pairs₀) := array_smooth ha B.pairs₀_smooth
  have hT' := smooth_time ha hT
  have hK : ChartSmooth (window 0 a) fun z => skewExtension (arrayField B.pairs₀ z) :=
    hT.map skewExtension.contDiff
  have hz {t : ℝ} (ht : t ∈ Icc 0 a) (x : X) : (t,x) ∈ slab a := ⟨ht,mem_univ _⟩
  have rate {κ : Type} [Fintype κ] {F : ChartPoint → EuclideanSpace ℝ κ}
      (hF : ChartSmooth (window 0 a) F) {p : ℝ≥0∞}
      (hp : LpPath (Icc 0 a) p volume fun t (x : X) => timeDerivative 0 a F (t,x)) :
      LpPath (Icc 0 a) p volume (slices (dotₜ (slab a) F)) :=
    lpPath_congr hp fun t ht => funext fun x => (dot_eq ha hF (fun _ _ => rfl) (hz ht x)).symm
  have hn : ChartSmooth (window 0 a) fun z => unitArray (B.n z) :=
    B.smooth_n.map unitArray.contDiff
  have hw : ChartSmooth (window 0 a) fun z => unitArray (B.n z)⁻¹ :=
    ((smooth_iff ha).mpr (B.smooth_n.smoothOn.inv fun _ hz => (B.n_pos hz).ne')).map
      unitArray.contDiff
  have hG : ChartSmooth (window 0 a) fun z => matrixArray (metricArray B z.1 z.2)⁻¹ :=
    (slabChart hm).inv_smooth.map matrixArray.contDiff
  have rn := bounded_rate ha hn (h.lapse_path.linear unitArray)
  have rw := bounded_rate ha hw (h.reciprocal.linear unitArray)
  have rG := bounded_rate ha hG (h.inverse.linear matrixArray)
  have rS := sobolev_rate ha hS h.slope
  have rA := classH_rate ha hA
  have dA {z : ChartPoint} (hz : z ∈ slab a) :
      dotₜ (slab a) (spaceArray (normalLabels hm hv hc)) z = timeDerivative 0 a
        (arrayField fun k : Fin 3 × Fin 4 × Fin 4 => B.conn k.1.succ k.2.1 k.2.2) z :=
    dot_eq ha hA.smooth (fun _ hy => space_entry hm hv hc hy) hz
  have dT {z : ChartPoint} (hz : z ∈ slab a) :
      dotₜ (slab a) (timeEntries (normalLabels hm hv hc)) z =
        skewExtension (timeDerivative 0 a (arrayField B.pairs₀) z) :=
    (dot_eq ha hK (fun _ hy => time_extension hm hv hc hy) hz).trans
      (time_component ha hT skewExtension hz)
  haveI : Fact ((1:ℝ≥0∞) ≤ 2) := ⟨one_le_two⟩
  exact
  { metric := ⟨(classB_rate ha hM).1,rate hM.bounded.smooth (classB_rate ha hM).2⟩
    inverse := ⟨rG.1,rate hG rG.2⟩
    lapse := ⟨rn.1,rate hn rn.2⟩
    inverse_lapse := ⟨rw.1,rate hw rw.2⟩
    frame := ⟨(classB_rate ha hE).1,rate hE.bounded.smooth (classB_rate ha hE).2⟩
    metric_gradient := (hPath_iff ha.le).mpr (classH_rate ha hM.gradient).1
    frame_gradient := (hPath_iff ha.le).mpr (classH_rate ha hE.gradient).1
    space := ⟨(hPath_iff ha.le).mpr (rA.1.congr fun t ht => funext fun x =>
        space_entry hm hv hc (hz ht x)),
      (hPath_iff ha.le).mpr (rA.2.congr fun t ht => funext fun x => dA (hz ht x))⟩
    accel := ⟨(hPath_iff ha.le).mpr (rS.1.congr fun t ht => funext fun x =>
        accel_label hm hv hc (hz ht x)),
      (hPath_iff ha.le).mpr (rS.2.congr fun t ht => funext fun x =>
        dot_eq ha hS (fun _ hy => accel_label hm hv hc hy) (hz ht x))⟩
    space_second := lpPath_congr (sobolev_lebesgue ha.le (classH_rate ha (hA.time ha)).2
        (fun t ht => (slice_smooth ((hA.time ha).time ha).smooth ht).continuous.measurable)
        2 le_rfl) fun t ht => funext fun x =>
          (dot_eq ha (hA.time ha).smooth (fun _ hy => dA hy) (hz ht x)).symm
    time := ⟨lpPath_congr (lpPath_linear skewExtension h.temporal) fun t ht => funext fun x =>
        (time_extension hm hv hc (hz ht x)).symm,
      lpPath_congr (lpPath_linear skewExtension h.temporal_time) fun t ht => funext fun x =>
        (dT (hz ht x)).symm⟩
    time_gradient := ⟨(hPath_iff ha.le).mpr ((h.temporal_gradient.linear
          (mapGradient skewExtension)).congr fun t ht => funext fun x =>
        (spaceGradient_congr (fun _ hy => time_extension hm hv hc hy) (hz ht x)).trans
          (gradient_linear skewExtension hT (hz ht x))),
      (hPath_iff ha.le).mpr ((h.temporal_gradient_time.linear
          (mapGradient skewExtension)).congr fun t ht => funext fun x =>
        (spaceGradient_congr (fun _ hy => dT hy) (hz ht x)).trans
          (gradient_linear skewExtension hT' (hz ht x)))⟩ }

omit h in
theorem frameD_label {κ κ' : Type} [Fintype κ] {F : ChartPoint → EuclideanSpace ℝ κ}
    {U : κ' → ChartPoint → ℝ} {σ : κ' → κ} (he : ∀ j, ∀ z ∈ slab a, F z (σ j) = U j z)
    (k : Fin 3 × κ') : ∀ z ∈ slab a,
      frameD (normalLabels hm hv hc) F z (k.1,σ k.2) = B.d U k z := fun z hz => by
  change fderivWithin ℝ (fun y => F y (σ k.2)) (slab a) z (0,(B.e k.1.succ z).2) =
    fderivWithin ℝ (U k.2) (slab a) z (B.e k.1.succ z)
  rw [fderivWithin_congr (fun y hy => he k.2 y hy) (he k.2 z hz),← B.e_succ hz k.1]

omit h in
theorem normalD_label (q : Pair) : ∀ z ∈ slab a,
    normalD (normalLabels hm hv hc) (timeEntries (normalLabels hm hv hc)) z q.val =
      B.dt B.pairs₀ q z := fun z hz => by
  have hK : ChartSmooth (window 0 a) fun z => skewExtension (arrayField B.pairs₀ z) :=
    (array_smooth B.length B.pairs₀_smooth).map skewExtension.contDiff
  have hq : EqOn (fun y => (EuclideanSpace.proj q.val : EuclideanSpace ℝ (Fin 4 × Fin 4) →L[ℝ] ℝ)
      (skewExtension (arrayField B.pairs₀ y))) (B.pairs₀ q) (slab a) := fun y _ => by
    change skewExtension (arrayField B.pairs₀ y) q.val = _
    rw [skewExtension_apply,dif_pos q.property]
    rfl
  have hs : ChartSmooth (window 0 a) (B.pairs₀ q) :=
    (smooth_iff B.length).mpr (B.pairs₀_smooth q)
  change (B.n z)⁻¹ * dotₜ (slab a) (timeEntries (normalLabels hm hv hc)) z q.val =
    fderivWithin ℝ (B.pairs₀ q) (slab a) z ((B.n z)⁻¹,(0:X))
  rw [dot_eq B.length hK (fun _ hy => time_extension hm hv hc hy) hz]
  have h₁ := time_component B.length hK
    (EuclideanSpace.proj q.val : EuclideanSpace ℝ (Fin 4 × Fin 4) →L[ℝ] ℝ) hz
  rw [LowReference.timeDerivative_congr hq hz,timeDerivative_eq B.length hs hz] at h₁
  have h₂ : (((B.n z)⁻¹,(0:X)) : ChartPoint) = (B.n z)⁻¹ • ((1:ℝ),(0:X)) :=
    Prod.ext (mul_one _).symm (smul_zero _).symm
  rw [h₂,map_smul,smul_eq_mul]
  exact congrArg ((B.n z)⁻¹ * ·) h₁.symm

include hm hv hc in
/-- The five paths of `A₀` and its derivatives in the independent entries. -/
theorem temporal_paths : ArrayMeet a {4,⊤} B.pairs₀ ∧ ArrayMeet a {2,3} (B.d B.pairs₀) ∧
    ArrayPath a (3/2) (B.d (B.d B.pairs₀)) ∧ ArrayPath a (42/13) (B.dt B.pairs₀) ∧
    ArrayPath a (14/9) (B.d (B.dt B.pairs₀)) := by
  have hO := ((Connection.Temporal.Continuity.temporal_norms.2 (Framed.setting hm)) 0 a
    (normalLabels hm hv hc) Λ ν (labels_pointwise hm hv hc h) (labels_input hm hv hc h)).1
  have proj {κ κ' : Type} [Fintype κ] [Fintype κ'] {F : ChartPoint → EuclideanSpace ℝ κ}
      {U : κ' → ChartPoint → ℝ} (σ : κ' → κ) (he : ∀ j, ∀ z ∈ slab a, F z (σ j) = U j z)
      {p : ℝ≥0∞} (hp : 1 ≤ p) (hF : LpPath (Icc 0 a) p volume (slices F)) : ArrayPath a p U :=
    (array_path hp).mpr fun j => lpPath_congr ((array_path hp).mp hF (σ j)) fun t ht =>
      funext fun x => he j (t,x) ⟨ht,mem_univ _⟩
  have h₀ (q : Pair) (z : ChartPoint) (hz : z ∈ slab a) :
      timeEntries (normalLabels hm hv hc) z q.val = B.pairs₀ q z := by
    rw [time_extension hm hv hc hz,skewExtension_apply,dif_pos q.property]
    rfl
  have h₁ := frameD_label hm hv hc h₀
  have h₂ := frameD_label hm hv hc (σ := fun k : Fin 3 × Pair => (k.1,k.2.val)) h₁
  have h₃ := normalD_label hm hv hc
  have h₄ := frameD_label hm hv hc h₃
  refine ⟨(interPath_iff (by simp)).mpr fun p hp => ?_,(interPath_iff (by simp)).mpr fun p hp => ?_,
    proj (fun k : Fin 3 × Fin 3 × Pair => (k.1,k.2.1,k.2.2.val)) h₂ ?_ hO.second,
    proj Subtype.val h₃ ?_ hO.normal,
    proj (fun k : Fin 3 × Pair => (k.1,k.2.val)) h₄ ?_ hO.normal_gradient⟩
  · rcases Finset.mem_insert.mp hp with rfl | hp
    · exact proj Subtype.val h₀ (by norm_num) hO.four
    · rw [Finset.mem_singleton.mp hp]
      exact proj Subtype.val h₀ le_top hO.top
  · rcases Finset.mem_insert.mp hp with rfl | hp
    · exact proj (fun k : Fin 3 × Pair => (k.1,k.2.val)) h₁ one_le_two hO.first_two
    · rw [Finset.mem_singleton.mp hp]
      exact proj (fun k : Fin 3 × Pair => (k.1,k.2.val)) h₁ (by norm_num) hO.first_three
  all_goals exact (ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)).mpr (by norm_num)

end Product

end Curvature.Coulomb.TimeRecord
