import Curvature.Coulomb.TimeRecord.Temporal

/-!
# The wave operator on fields in the labels

For `st:fd198-1:time-record`. Let `w = n⁻¹` and `Z_i = e_i u` for a field u of the class `𝒩`. In the
labels `□u = -w ∂ₜ(w ∂ₜu) + ∑ e_i Z_i - ∑ (A_i)_{li} Z_l + ∑ a_i Z_i`. From
`D_q w = -w ∑ g_{qγ} E_i^γ a_i` and the path of `(a_i)` in `C¹(I;H²)` the fields `D_q w` and
`D_q ∂ₜw = ∂ₜ D_q w` are continuous in `L²`. So all factors are bounded fields whose spatial
derivatives are continuous paths in `L²`, a property that is stable under sums and products.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Matrix Topology Matrix.Norms.Frobenius
open scoped Curvature.Coulomb
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Coulomb.TimeRecord

open Bel (ChartPoint ChartSmooth)
open Connection.Temporal (array_path)
open Connection.Temporal.Continuity (Rated Spaced Unif path_bounded)
open Coulomb.Window (LpPath SobolevPath)
open Harmonic (X)
open LowReference (ClassB ClassH ClassN arrayField slice_smooth smooth_iff smooth_time
  spaceGradient spacePartial spacePartial_eq timeDerivative timeDerivative_eq window
  window_closure window_unique)
open Optical.Lapse (Framed slab)
open Sobolev (axis classicalGradient)
open Strategy.NormalGraph (metricArray)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

/-- The closed slab as a domain of the calculus of paths. -/
def labelSlab {a : ℝ} (ha : 0 < a) : Connection.Temporal.Continuity.Slab where
  a := 0
  b := a
  Ω := slab a
  le := ha.le
  mem _ hs _ := ⟨hs,mem_univ _⟩
  unique := window_unique ha
  closure := window_closure ha

/-- The fields with a continuous path in `L^p`. -/
abbrev Steady {a : ℝ} (ha : 0 < a) (p : ℝ≥0∞) (f : ChartPoint → ℝ) : Prop :=
  Unif (fun _ : Unit => labelSlab ha) p fun _ => f

/-- The smooth fields that are continuous paths in `L^p` together with their time derivative. -/
abbrev Moving {a : ℝ} (ha : 0 < a) (p : ℝ≥0∞) (f : ChartPoint → ℝ) : Prop :=
  Rated (fun _ : Unit => labelSlab ha) p fun _ => f

/-- The smooth fields with a continuous path in `L^∞` whose spatial derivatives are continuous paths
in `L²`. -/
abbrev Tame {a : ℝ} (ha : 0 < a) (f : ChartPoint → ℝ) : Prop :=
  Spaced (fun _ : Unit => labelSlab ha) 2 fun _ => f

section Fields

variable {a : ℝ} (ha : 0 < a) {f g : ChartPoint → ℝ} {p : ℝ≥0∞}

theorem steady_path [Fact (1 ≤ p)]
    (h : LpPath (Icc 0 a) p volume fun t (x : X) => f (t,x)) : Steady ha p f := by
  obtain ⟨K,hK⟩ := path_bounded isCompact_Icc h
  exact ⟨fun _ => h,K,fun _ => hK⟩

theorem tame_congr (h : Tame ha f) (he : EqOn g f (slab a)) : Tame ha g :=
  h.congr fun _ => he.symm

theorem tame_mul (hf : Tame ha f) (hg : Tame ha g) : Tame ha fun z => f z * g z :=
  hf.mul one_le_two hg

theorem tame_add (hf : Tame ha f) (hg : Tame ha g) : Tame ha fun z => f z + g z :=
  hf.add one_le_two hg

theorem tame_sum {ι : Type*} (s : Finset ι) {u : ι → ChartPoint → ℝ}
    (h : ∀ i ∈ s, Tame ha (u i)) : Tame ha fun z => ∑ i ∈ s, u i z :=
  Spaced.sum (S := fun _ : Unit => labelSlab ha) s one_le_two fun i hi => h i hi

theorem time_label (hf : ChartSmooth (window 0 a) f) :
    EqOn (timeDerivative 0 a f) ((labelSlab ha).dt f) (slab a) := fun _ hz =>
  timeDerivative_eq ha hf hz

/-- A field of the class `ℬ` is tame. -/
theorem classB_tame (hf : ClassB 0 a f) : Tame ha f where
  smooth _ := hf.bounded.smooth
  value := steady_path ha (classB_rate ha hf).1
  part γ := by
    haveI : Fact ((1:ℝ≥0∞) ≤ 2) := ⟨one_le_two⟩
    have hp := hf.partialH γ
    refine steady_path ha (lpPath_congr (sobolev_lebesgue ha.le (classH_rate ha hp).1
      (fun t ht => (slice_smooth hp.smooth ht).continuous.measurable) 2 le_rfl) fun t ht =>
        funext fun x => ?_)
    exact spacePartial_eq hf.bounded.smooth ⟨ht,mem_univ _⟩ γ

theorem classH_tame (hf : ClassH 0 a f) : Tame ha f := classB_tame ha (hf.toN ha).toClassB

theorem classB_moving (hf : ClassB 0 a f) : Moving ha ⊤ f where
  smooth _ := hf.bounded.smooth
  value := steady_path ha (classB_rate ha hf).1
  rate := (steady_path ha (classB_rate ha hf).2).congr fun _ => time_label ha hf.bounded.smooth

/-- The spatial derivatives of a tame field form a path in `L²`. -/
theorem tame_gradient {κ : Type} [Fintype κ] {U : κ → ChartPoint → ℝ} (h : ∀ k, Tame ha (U k)) :
    LpPath (Icc 0 a) 2 volume fun t (x : X) => spaceGradient (arrayField U) (t,x) := by
  have hs (k : κ) : ChartSmooth (window 0 a) (U k) := (h k).smooth ()
  have hU : ChartSmooth (window 0 a) (arrayField U) := array_smooth ha fun k => (hs k).smoothOn
  refine (array_path one_le_two).mpr fun q => (array_path one_le_two).mpr fun k => ?_
  refine lpPath_congr (((h k).part q).path ()) fun t ht => funext fun x => ?_
  have hz : ((t,x) : ChartPoint) ∈ window 0 a := ⟨ht,mem_univ _⟩
  exact (spacePartial_eq (hs k) hz q).symm.trans (LowReference.partial_linear hU
    (EuclideanSpace.proj k : EuclideanSpace ℝ κ →L[ℝ] ℝ) hz q)

/-- The spatial gradient of a tame field is square integrable on each leaf. -/
theorem tame_energy (h : Tame ha f) {t : ℝ} (ht : t ∈ Icc 0 a) :
    MemLp (classicalGradient fun x : X => f (t,x)) 2 volume := by
  refine MemLp.of_eval_piLp fun q => ?_
  have h₁ := (h.part q).memLp (d := ()) ht
  have h₂ : (fun x : X => (labelSlab ha).dx q f (t,x)) =
      fun x => classicalGradient (fun x : X => f (t,x)) x q :=
    funext fun x => (spacePartial_eq (h.smooth ()) ⟨ht,mem_univ _⟩ q).symm
  rwa [h₂] at h₁

end Fields

/-- The derivative along the unit normal in the labels. -/
theorem normal_label {a : ℝ} (B : Framed a) (f : ChartPoint → ℝ) {z : ChartPoint}
    (hz : z ∈ slab a) : fderivWithin ℝ f (slab a) z (B.e 0 z) =
      (B.n z)⁻¹ * (labelSlab B.length).dt f z := by
  have he : B.e 0 z = (B.n z)⁻¹ • ((1:ℝ),(0:X)) :=
    (B.e_zero hz).trans (Prod.ext (mul_one _).symm (smul_zero _).symm)
  rw [he,map_smul,smul_eq_mul]
  rfl

/-! ### The coefficients -/

section Coefficients

variable {a Λ ν : ℝ} {B : Framed a} (h : TimeInput B Λ ν)
include h

theorem slope_field (i : Fin 3) : Moving B.length 2 (logSlope B i) ∧
    Tame B.length (logSlope B i) := by
  have ha := B.length
  haveI : Fact ((1:ℝ≥0∞) ≤ 2) := ⟨one_le_two⟩
  have hS : ChartSmooth (window 0 a) (arrayField (logSlope B)) := array_smooth ha slope_smooth
  have hs : ChartSmooth (window 0 a) (logSlope B i) := (smooth_iff ha).mpr (slope_smooth i)
  let T : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj i
  have hr := sobolev_rate ha hs (h.slope.linear T)
  have hm (t : ℝ) (ht : t ∈ Icc 0 a) : Measurable fun x : X => logSlope B i (t,x) :=
    (slice_smooth hs ht).continuous.measurable
  have hm' (t : ℝ) (ht : t ∈ Icc 0 a) :
      Measurable fun x : X => timeDerivative 0 a (logSlope B i) (t,x) :=
    (slice_smooth (smooth_time ha hs) ht).continuous.measurable
  refine ⟨⟨fun _ => hs,steady_path ha (sobolev_lebesgue ha.le hr.1 hm 2 le_rfl),
    (steady_path ha (sobolev_lebesgue ha.le hr.2 hm' 2 le_rfl)).congr fun _ => time_label ha hs⟩,
    fun _ => hs,steady_path ha (sobolev_lebesgue ha.le hr.1 hm ⊤ le_top),fun γ => ?_⟩
  have hp := hr.1.partial (r := 1) (fun t ht => slice_smooth hs ht) γ
  have hq := sobolev_square ha.le hp fun t ht =>
    (((slice_smooth hs ht).continuous_fderiv (by simp)).clm_apply continuous_const).measurable
  exact steady_path ha (lpPath_congr hq fun t ht => funext fun x =>
    spacePartial_eq (z := (t,x)) hs ⟨ht,mem_univ _⟩ γ)

theorem reciprocal_moving : Moving B.length ⊤ fun z => (B.n z)⁻¹ := by
  have ha := B.length
  have hw : ChartSmooth (window 0 a) fun z => (B.n z)⁻¹ :=
    (smooth_iff ha).mpr (B.smooth_n.smoothOn.inv fun _ hz => (B.n_pos hz).ne')
  have hr := bounded_rate ha hw h.reciprocal
  exact ⟨fun _ => hw,steady_path ha hr.1,(steady_path ha hr.2).congr fun _ => time_label ha hw⟩

/-- `D_q w = -w ∑ g_{qγ} E_i^γ a_i` for `w = n⁻¹`. -/
theorem reciprocal_part (hm : B.Maximal) (hv : B.Vacuum) (hc : B.Coulomb) (q : Fin 3) :
    EqOn ((labelSlab B.length).dx q fun z => (B.n z)⁻¹) (fun z => -1 * ((B.n z)⁻¹ *
      ∑ γ, ∑ i, metricArray B z.1 z.2 q γ * (B.e i.succ z).2 γ * logSlope B i z)) (slab a) := by
  intro z hz
  have ha := B.length
  have hn := (B.n_pos hz).ne'
  have h₁ : (labelSlab ha).dx q B.n z = B.n z *
      ∑ γ, ∑ i, metricArray B z.1 z.2 q γ * (B.e i.succ z).2 γ * logSlope B i z := by
    refine (Connection.Temporal.Continuity.lapse_part (normalLabels hm hv hc) q hz).trans ?_
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun i _ => ?_
    have h₂ : (normalLabels hm hv hc).model.acc i z = logSlope B i z :=
      congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v i) (accel_label hm hv hc hz)
    rw [h₂]
    change B.n z * metricArray B z.1 z.2 q γ * (B.e i.succ z).2 γ * _ = _
    ring
  have h₂ := Connection.Temporal.Continuity.Slab.der_mul (S := labelSlab ha)
    (v := ((0:ℝ),(axis q : X))) B.smooth_n ((reciprocal_moving h).smooth ()) hz
  have h₃ : (labelSlab ha).der ((0:ℝ),(axis q : X)) (fun y => B.n y * (B.n y)⁻¹) z = 0 := by
    rw [Connection.Temporal.Continuity.Slab.der_congr (S := labelSlab ha) (h := fun _ => 1)
      (fun y hy => mul_inv_cancel₀ (B.n_pos hy).ne') hz,
      Connection.Temporal.Continuity.Slab.der_const]
  rw [h₃] at h₂
  dsimp only at h₂ ⊢
  have h₄ : (labelSlab ha).dx q (fun y => (B.n y)⁻¹) z =
      -((B.n z)⁻¹ * ((labelSlab ha).dx q B.n z * (B.n z)⁻¹)) := by
    refine mul_left_cancel₀ hn ?_
    rw [mul_neg,mul_inv_cancel_left₀ hn]
    exact (neg_eq_of_add_eq_zero_right h₂.symm).symm
  rw [h₄,h₁]
  field_simp

variable (hm : B.Maximal) (hv : B.Vacuum) (hc : B.Coulomb)
include hm hv hc

/-- The spatial derivatives of `n⁻¹` are continuous in `L²` with their time derivatives. -/
theorem reciprocal_gradient (q : Fin 3) :
    Moving B.length 2 ((labelSlab B.length).dx q fun z => (B.n z)⁻¹) :=
  (Rated.const_mul one_le_two (-1) (Rated.top_mul one_le_two (reciprocal_moving h)
    (Rated.sum _ one_le_two fun γ _ => Rated.sum _ one_le_two fun i _ =>
      Rated.top_mul one_le_two (Rated.top_mul le_top
        (classB_moving B.length (h.metric_entry q γ)) (classB_moving B.length (h.frame_entry γ i)))
          (slope_field h i).1))).congr fun _ => (reciprocal_part h hm hv hc q).symm

theorem reciprocal_tame : Tame B.length (fun z => (B.n z)⁻¹) ∧
    Tame B.length ((labelSlab B.length).dt fun z => (B.n z)⁻¹) := by
  have hw := reciprocal_moving h
  have hd := reciprocal_gradient h hm hv hc
  exact ⟨⟨hw.smooth,hw.value,fun q => (hd q).value⟩,
    fun _ => Connection.Temporal.Continuity.Slab.der_smooth (hw.smooth ()),hw.rate,
    fun q => (hd q).rate.congr fun _ =>
      Connection.Temporal.Continuity.Slab.der_comm (hw.smooth ())⟩

omit hm hv hc in
/-- Frame derivatives of a field whose spatial derivatives belong to `ℋ`. -/
theorem frame_derivative_class {f : ChartPoint → ℝ} (hf : ChartSmooth (window 0 a) f)
    (hp : ∀ p, ClassH 0 a (spacePartial p f)) (i : Fin 3) : ClassH 0 a (B.ds f i) :=
  (ClassH.sum Finset.univ fun p _ => ClassH.mul (h.frame_entry p i).bounded (hp p)).congr
    fun z hz => by
      change fderivWithin ℝ f (slab a) z (B.e i.succ z) = _
      rw [B.e_succ hz i]
      exact LowReference.direction_sum hf hz _

/-- The terms of `□u` in the labels. -/
def waveLabel (B : Framed a) (u : ChartPoint → ℝ) (z : ChartPoint) : ℝ :=
  -1 * ((B.n z)⁻¹ * ((labelSlab B.length).dt (fun y => (B.n y)⁻¹) z *
      (labelSlab B.length).dt u z + (B.n z)⁻¹ *
        (labelSlab B.length).dt ((labelSlab B.length).dt u) z)) +
    (∑ i, B.ds (B.ds u i) i z + ∑ l, (-1 * ∑ i : Fin 3, B.conn i.succ l.succ i.succ z) *
      B.ds u l z) + ∑ i, logSlope B i z * B.ds u i z

/-- All terms are bounded fields with spatial derivatives continuous in `L²`. -/
theorem wave_tame {u : ChartPoint → ℝ} (hu : ClassN 0 a u) : Tame B.length (waveLabel B u) := by
  have ha := B.length
  obtain ⟨h₁,h₂⟩ := reciprocal_tame h hm hv hc
  have hs := hu.bounded.smooth
  have hs' := (hu.time ha).bounded.smooth
  have e₁ := time_label ha hs
  have e₂ : EqOn ((labelSlab ha).dt ((labelSlab ha).dt u))
      (timeDerivative 0 a (timeDerivative 0 a u)) (slab a) := fun z hz =>
    (Connection.Temporal.Continuity.Slab.der_congr (S := labelSlab ha) e₁.symm hz).trans
      (time_label ha hs' hz).symm
  have t₁ : Tame ha ((labelSlab ha).dt u) :=
    tame_congr ha (classB_tame ha (hu.time ha).toClassB) e₁.symm
  have t₂ : Tame ha ((labelSlab ha).dt ((labelSlab ha).dt u)) :=
    tame_congr ha (classB_tame ha ((hu.time ha).time ha).toClassB) e₂
  have hZ (i : Fin 3) : ClassH 0 a (B.ds u i) :=
    frame_derivative_class h hs (fun p => hu.toClassB.partialH p) i
  have hZ' (i : Fin 3) : ClassH 0 a (B.ds (B.ds u i) i) :=
    frame_derivative_class h (hZ i).smooth (fun p => (hZ i).space ha p) i
  have c (k : ℝ) : Tame ha fun _ => k := classB_tame ha (.const k)
  refine tame_add ha (tame_add ha (tame_mul ha (c _) (tame_mul ha h₁ (tame_add ha
    (tame_mul ha h₂ t₁) (tame_mul ha h₁ t₂)))) (tame_add ha (tame_sum ha _ fun i _ =>
      classH_tame ha (hZ' i)) (tame_sum ha _ fun l _ => tame_mul ha (tame_mul ha (c _)
        (tame_sum ha _ fun i _ => classH_tame ha (h.conn_class i l.succ i.succ)))
          (classH_tame ha (hZ l))))) (tame_sum ha _ fun i _ =>
            tame_mul ha (slope_field h i).2 (classH_tame ha (hZ i)))

/-- A field of the class `𝒩` and its derivative along the unit normal belong to `L⁶(dx)` with
spatial gradient in `L²(dx)`, on each leaf. -/
theorem normal_energy {u : ChartPoint → ℝ} (hu : ClassN 0 a u) {t : ℝ} (ht : t ∈ Icc 0 a) :
    (MemLp (fun x : X => u (t,x)) 6 volume ∧
      MemLp (classicalGradient fun x : X => u (t,x)) 2 volume) ∧
    MemLp (fun x : X => fderivWithin ℝ u (slab a) (t,x) (B.e 0 (t,x))) 6 volume ∧
      MemLp (classicalGradient fun x : X => fderivWithin ℝ u (slab a) (t,x) (B.e 0 (t,x)))
        2 volume := by
  have ha := B.length
  have e₁ := time_label ha hu.bounded.smooth
  have t₁ : Tame ha ((labelSlab ha).dt u) :=
    tame_congr ha (classB_tame ha (hu.time ha).toClassB) e₁.symm
  have h₁ : MemLp (fun x : X => (labelSlab ha).dt u (t,x)) 6 volume :=
    (hu.time ha).six t ht |>.congr_norm
      (((t₁.value.path ()).borel t ht).aestronglyMeasurable)
        (Eventually.of_forall fun x => congrArg norm (e₁ ⟨ht,mem_univ _⟩))
  refine ⟨⟨hu.six t ht,tame_energy ha (classB_tame ha hu.toClassB) ht⟩,?_,
    tame_energy ha (tame_congr ha (tame_mul ha (reciprocal_tame h hm hv hc).1 t₁)
      fun z hz => normal_label B u hz) ht⟩
  rw [show (fun x : X => fderivWithin ℝ u (slab a) (t,x) (B.e 0 (t,x))) = fun x : X =>
    (B.n (t,x))⁻¹ * (labelSlab ha).dt u (t,x) from funext fun x => normal_label B u ⟨ht,mem_univ _⟩]
  exact h₁.mul' ((reciprocal_moving h).value.memLp (d := ()) ht)

end Coefficients

end Curvature.Coulomb.TimeRecord
