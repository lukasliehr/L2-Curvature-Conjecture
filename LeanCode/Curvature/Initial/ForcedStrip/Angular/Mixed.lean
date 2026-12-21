import Curvature.Initial.ForcedStrip.Angular.Jet
import Curvature.Initial.ForcedStrip.Levels.Joint

/-!
# Commuting angular and spatial derivatives

Definition 49.7 (`st:initial-angular:variations`). Use joint smoothness
on an open product to commute the derivatives as continuous linear maps.
The spatial derivative here is the original strip differential, even
when used in a first or second derivative of an ambient tensor field.
-/

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (form form_symm field)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Cap

variable {u : Ambient × ℝ → E} {O : Set (Ambient × ℝ)} {x : Ambient} {t : ℝ}

theorem mixed_derivative (ho : IsOpen O) (hu : ContDiffOn ℝ ∞ u O)
    (hp : (x,t) ∈ O) :
    deriv (fun s => fderiv ℝ (fun y => u (y,s)) x) t =
    fderiv ℝ (fun y => deriv (fun s => u (y,s)) t) x := by
  let L := ContinuousLinearMap.inl ℝ Ambient ℝ
  let R : ((Ambient × ℝ) →L[ℝ] E) →L[ℝ] Ambient →L[ℝ] E :=
    (ContinuousLinearMap.compL ℝ Ambient (Ambient × ℝ) E).flip L
  let I := fun s : ℝ => (x,s)
  let J := fun y : Ambient => (y,t)
  have hi : HasDerivAt I (0,1) t := (hasDerivAt_const t x).prodMk (hasDerivAt_id' t)
  have hj : HasFDerivAt J L x := hasFDerivAt_prodMk_left x t
  have hc := hu.contDiffAt (ho.mem_nhds hp)
  have hd := ((hc.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have ha : (fun s => fderiv ℝ (fun y => u (y,s)) x) =ᶠ[𝓝 t]
      R ∘ ((fderiv ℝ u) ∘ I) := by
    filter_upwards [hi.continuousAt.preimage_mem_nhds (ho.mem_nhds hp)] with s hs
    have hh := (hu.contDiffAt (ho.mem_nhds hs)).differentiableAt (by simp)
    exact (hh.hasFDerivAt.comp x (hasFDerivAt_prodMk_left x s)).fderiv
  have hb : (fun y => deriv (fun s => u (y,s)) t) =ᶠ[𝓝 x]
      (fun y => ((fderiv ℝ u) ∘ J) y (0,1)) := by
    filter_upwards [hj.continuousAt.preimage_mem_nhds (ho.mem_nhds hp)] with y hy
    have hh := (hu.contDiffAt (ho.mem_nhds hy)).differentiableAt (by simp)
    exact (hh.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t y).prodMk (hasDerivAt_id' t))).deriv
  rw [ha.deriv_eq,hb.fderiv_eq,(R.hasFDerivAt.comp_hasDerivAt t
    (hd.comp_hasDerivAt t hi)).deriv,
    (Chart.hasFDerivAt_eval (hd.comp x hj) ((0,1) : Ambient × ℝ)).fderiv]
  ext1 v
  exact (hc.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).isSymmSndFDerivAt
    (by simp) (0,1) (v,0)

theorem mixed_iterated (ho : IsOpen O) (hu : ContDiffOn ℝ ∞ u O)
    (hp : (x,t) ∈ O) (i : ℕ) :
    iteratedDeriv i (fun s => fderiv ℝ (fun y => u (y,s)) x) t =
    fderiv ℝ (fun y => iteratedDeriv i (fun s => u (y,s)) t) x := by
  induction i generalizing t with
  | zero => simp
  | succ i ih =>
    rw [iteratedDeriv_succ]
    have he : iteratedDeriv i (fun s => fderiv ℝ (fun y => u (y,s)) x) =ᶠ[𝓝 t]
        (fun s => fderiv ℝ (fun y => along i u (y,s)) x) := by
      have hh : Continuous (fun s : ℝ => (x,s)) := continuous_const.prodMk continuous_id
      filter_upwards [hh.continuousAt.preimage_mem_nhds (ho.mem_nhds hp)] with s hs using ih hs
    rw [he.deriv_eq,mixed_derivative ho (smooth_along ho hu i) hp]
    simp only [along,iteratedDeriv_succ]

end Cap

variable {T : Types} {CL ε : ℝ} {g k : Field} {F : Phase} {w : Sphere}
    {x : Ambient} {A : Sphere → Ambient → E}

theorem Phase.strip_mem (F : Phase) (w : Sphere) (hx : x ∈ F.inside w) :
    F.S w ∈ 𝓝 x :=
  mem_of_superset ((F.open_inside w).mem_nhds hx) fun _ h => h.1

theorem JointRegular.mixed (hA : JointRegular F A) (H : Datum T CL ε g k F)
    (d : Direction w) (hx : x ∈ F.inside w) (i : ℕ) :
    F.variation w d (fun z y => fderivWithin ℝ (A z) (F.S z) y) i x =
      fderivWithin ℝ (F.variation w d A i) (F.S w) x := by
  obtain ⟨r,hr,hb⟩ := H.common_region d hx
  have hu := hA.along_arc d isOpen_ball isOpen_Ioo hb
  have hh : (x,(0:ℝ)) ∈ ball x r ×ˢ Ioo (-r) r :=
    ⟨mem_ball_self hr,neg_lt_zero.mpr hr,hr⟩
  have he : (fun t => fderivWithin ℝ (A (d.arc t)) (F.S (d.arc t)) x) =ᶠ[𝓝 (0:ℝ)]
      (fun t => fderiv ℝ (A (d.arc t)) x) := by
    filter_upwards [H.inverse.arc_inside d hx] with t ht using
      fderivWithin_of_mem_nhds (F.strip_mem _ ht)
  have he' : F.variation w d A i =ᶠ[𝓝 x]
      (fun y => iteratedDeriv i (fun s => A (d.arc s) y) 0) := by
    filter_upwards [(F.open_inside w).mem_nhds hx] with y hy using
      hA.variation_inside H.inverse d i hy
  rw [hA.differential.variation_inside H.inverse d i hx,he.iteratedDeriv_eq,
    fderivWithin_of_mem_nhds (F.strip_mem w hx),he'.fderiv_eq]
  exact Cap.mixed_iterated (isOpen_ball.prod isOpen_Ioo) hu hh i

theorem JointRegular.differential_jet (hA : JointRegular F A) (H : Datum T CL ε g k F)
    (d : Direction w) (hx : x ∈ F.inside w) :
    Jet (fun t => fderivWithin ℝ (A (d.arc t)) (F.S (d.arc t)) x)
      (fderivWithin ℝ (A w) (F.S w) x)
      (fderivWithin ℝ (F.variation w d A 1) (F.S w) x)
      (fderivWithin ℝ (F.variation w d A 2) (F.S w) x) := by
  rw [← hA.mixed H d hx 1,← hA.mixed H d hx 2]
  exact hA.differential.jet d H.inverse hx

theorem JointRegular.mixed_closed (hA : JointRegular F A) (H : Datum T CL ε g k F)
    (d : Direction w) (i : ℕ) :
    EqOn (F.variation w d (fun z y => fderivWithin ℝ (A z) (F.S z) y) i)
      (fderivWithin ℝ (F.variation w d A i) (F.S w)) (F.S w) :=
  EqOn.of_subset_closure (fun _ hx => hA.mixed H d hx i)
    (hA.differential.variation H.inverse d i).smooth.continuousOn
    ((hA.variation H.inverse d i).differential (F.unique w)).smooth.continuousOn
    (fun _ hy => hy.1) (F.inside_dense w)

theorem JointRegular.second_differential_jet (hA : JointRegular F A) (H : Datum T CL ε g k F)
    (d : Direction w) (hx : x ∈ F.inside w) :
    Jet (fun t => fderivWithin ℝ (fderivWithin ℝ (A (d.arc t)) (F.S (d.arc t)))
        (F.S (d.arc t)) x)
      (fderivWithin ℝ (fderivWithin ℝ (A w) (F.S w)) (F.S w) x)
      (fderivWithin ℝ (fderivWithin ℝ (F.variation w d A 1) (F.S w)) (F.S w) x)
      (fderivWithin ℝ (fderivWithin ℝ (F.variation w d A 2) (F.S w)) (F.S w) x) := by
  have he (i) := fderivWithin_congr (𝕜 := ℝ) (hA.mixed_closed H d i)
    (hA.mixed_closed H d i hx.1)
  rw [← he 1,← he 2]
  exact hA.differential.differential_jet H d hx

theorem Datum.joint_kNN (H : Datum T CL ε g k F) :
    JointRegular F (fun z y => form (k y) (F.N g z y) (F.N g z y)) := by
  have hk : ContDiff ℝ ∞ (field k) :=
    contDiffOn_univ.mp (RicciCoordinates.field_regular H.ambient.data.tensor.contDiffOn)
  exact ((JointRegular.fixed hk).apply (H.inverse.joint_N H.ambient)).apply
    (H.inverse.joint_N H.ambient)

theorem Datum.grad_a_jet (H : Datum T CL ε g k F) (d : Direction w)
    (hx : x ∈ F.inside w) :
    Jet (fun t => F.gradScalar g (d.arc t) (F.a g (d.arc t)) x)
      (F.gradScalar g w (F.a g w) x)
      (F.gradScalar g w (F.v w g d) x)
      (F.gradScalar g w (F.secondLapse w g d) x) :=
  ((H.inverse.joint_a H.ambient).differential_jet H d hx).linear (form (g x)).inverse

theorem Datum.variation_grad_a (H : Datum T CL ε g k F) (d : Direction w)
    (hx : x ∈ F.S w) :
    F.variation w d (fun z => F.gradScalar g z (F.a g z)) 1 x =
      F.gradScalar g w (F.v w g d) x ∧
    F.variation w d (fun z => F.gradScalar g z (F.a g z)) 2 x =
      F.gradScalar g w (F.secondLapse w g d) x := by
  have he (y) (hy : y ∈ F.inside w) :=
    ((H.inverse.joint_grad_a H.ambient).jet d H.inverse hy).eq (H.grad_a_jet d hy) .rfl
  have hh (i : ℕ) := ((H.inverse.joint_grad_a H.ambient).variation H.inverse d i).smooth.continuousOn
  have hg (i : ℕ) := (((H.ambient.joint_inverse F).restrict w).apply
    (((H.inverse.joint_a H.ambient).variation H.inverse d i).differential (F.unique w))).smooth.continuousOn
  exact ⟨EqOn.of_subset_closure (fun y hy => (he y hy).1) (hh 1) (hg 1)
    (fun _ hy => hy.1) (F.inside_dense w) hx,
    EqOn.of_subset_closure (fun y hy => (he y hy).2) (hh 2) (hg 2)
    (fun _ hy => hy.1) (F.inside_dense w) hx⟩

end Curvature.Initial.ForcedStrip
