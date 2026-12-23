import Curvature.Optical.MassiveShear.FaceConnection
import Curvature.Optical.MassiveShear.Residual.Quadratic

/-!
# Closed optical data with a given phase

For Theorem `st:fd115-2:massive`. The sharp prefix and the massive shear use two calculi on the
same closed slab, closed optical data with a decreasing function `U` and a normal product with an
increasing phase `u`. If the lapse, the slice metrics and `U = -u` agree on the closed slab, then
the metric, the connection, the null frame, the optical coefficients and the curvature agree at all
points of the closed slab, since both calculi differentiate within the slab.
-/

open Filter Set Module Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.MassiveShear.Prefix

open AngularGeometry AngularGeometry.NormalSlab
open Angular (Sphere Space)
open _root_.Curvature.Chart (Form Lin)
open ClosedData (coords)

variable {S : ℝ} {G : Geometry S} {θ : Sphere} {d : ClosedData 0 S Space Space}

/-- The closed optical data have the lapse, the slice metrics and the negative phase of the
geometry at the angle `θ`, at all points of the closed slab. -/
structure Realizes (d : ClosedData 0 S Space Space) (G : Geometry S) (θ : Sphere) : Prop where
  full : ∀ p : ℝ × Space, p.1 ∈ Icc 0 S → p ∈ d.Ω
  lapse : ∀ p : ℝ × Space, p.1 ∈ Icc 0 S → d.ambient.n p = G.slab.n p
  slices : ∀ t ∈ Icc 0 S, d.ambient.h t = G.slab.h t
  phase : ∀ p : ℝ × Space, p.1 ∈ Icc 0 S → d.U p = -G.phase.phase θ p

theorem realizes_closed (G : Geometry S) (θ : Sphere) : Realizes (G.closed θ) G θ :=
  ⟨fun _ _ => mem_univ _,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩

local notation "ρ₀" => chartAt Space (0 : Space)
local notation "𝓒" => ClosedData.cylinder 0 S Space

namespace Realizes

variable (H : Realizes d G θ) {p : ℝ × Space} (hp : p.1 ∈ Icc 0 S)
include H hp

theorem domain : p ∈ d.domain := ⟨⟨hp,mem_univ _⟩,H.full p hp⟩

theorem metric_eq : d.metricIn ρ₀ p = G.slab.metric p := by
  have h : d.ambient.spatialIn ρ₀ p = G.slab.h p.1 p.2 :=
    (coefficients_self (d.ambient.h p.1) 0 p.2).trans (by rw [H.slices _ hp])
  change ClosedData.productForm (d.ambient.n p) (d.ambient.spatialIn ρ₀ p) = _
  rw [h,H.lapse p hp]
  rfl

omit H hp in
theorem metricIn_slab (p : ℝ × Space) : G.slab.metricIn ρ₀ p = G.slab.metric p := by
  have h : G.slab.spatialIn ρ₀ p = G.slab.h p.1 p.2 := coefficients_self (G.slab.h p.1) 0 p.2
  change ClosedData.productForm (G.slab.n p) (G.slab.spatialIn ρ₀ p) = _
  rw [h]
  rfl

omit hp in
theorem metric_near : EqOn (d.metricIn ρ₀) (G.slab.metricIn ρ₀) 𝓒 := fun q hq =>
  (H.metric_eq hq.1).trans (metricIn_slab q).symm

theorem connection_eq : d.Γ ρ₀ p = G.conn p := by
  have hq : p ∈ 𝓒 := ⟨hp,mem_univ _⟩
  rw [ClosedData.Γ,H.metric_near hq,fderivWithin_congr H.metric_near (H.metric_near hq)]
  rfl

theorem TU_eq : d.TU p = (G.closed θ).TU p := by
  have h : EqOn (fun t => d.U (t,p.2)) (fun t => (G.closed θ).U (t,p.2)) (Icc 0 S) :=
    fun t ht => H.phase (t,p.2) ht
  rw [ClosedData.TU,ClosedData.TU,H.lapse p hp,derivWithin_congr h (h hp)]
  rfl

theorem b_eq : d.b p = G.phase.b p θ := by
  rw [ClosedData.b,H.TU_eq hp]
  exact G.phase.closed_b (mem_univ θ) G.pos rfl G.vacuum G.maximal p

theorem T_eq : d.T p = G.slab.T p := by
  rw [ClosedData.T,H.lapse p hp]
  rfl

theorem V_eq : d.V p = G.phase.N p θ := by
  have h : d.gradU p = (G.closed θ).gradU p := by
    rw [ClosedData.gradU,ClosedData.gradU,H.slices _ hp]
    exact congrArg (fun f : Space → ℝ => gradient 𝓘(ℝ,Space) (G.slab.h p.1) f p.2)
      (funext fun x => H.phase (p.1,x) hp)
  rw [ClosedData.V,H.b_eq hp,h,← G.phase.closed_b (mem_univ θ) G.pos rfl G.vacuum G.maximal p]
  exact G.phase.closed_V (mem_univ θ) G.pos rfl G.vacuum G.maximal p

theorem L_eq : d.L p = G.phase.L p θ := by
  rw [ClosedData.L,H.T_eq hp,H.V_eq hp]
  rfl

theorem B_eq : d.B p = G.phase.B p θ := by
  rw [ClosedData.B,H.T_eq hp,H.V_eq hp]
  rfl

/-! ### The fields in the identity chart -/

omit H hp in
theorem linear_space (x : Space) (v : ℝ × Space) :
    ClosedData.linear (chart_mem_maximalAtlas (I := 𝓘(ℝ,Space)) (n := ∞) (0 : Space))
      (mem_univ x) v = v :=
  Prod.ext rfl (DFunLike.congr_fun (mfderiv_id (I := 𝓘(ℝ,Space)) (x := x)) v.2)

theorem TIn_eq : d.TIn ρ₀ p = G.slab.T p := by
  have h := d.linear_T (p := p) (chart_mem_maximalAtlas (0 : Space)) (mem_univ _)
  rw [linear_space,H.T_eq hp] at h
  exact h.symm

theorem VIn_eq : ((0:ℝ),d.VIn ρ₀ p) = G.phase.N p θ := by
  have h := d.linear_V (chart_mem_maximalAtlas (0 : Space)) (H.domain hp) (mem_univ _)
  rw [linear_space,H.V_eq hp] at h
  exact h.symm

theorem LIn_eq : d.LIn ρ₀ p = G.phase.L p θ := by
  have h := d.linear_L (chart_mem_maximalAtlas (0 : Space)) (H.domain hp) (mem_univ _)
  rw [linear_space,H.L_eq hp] at h
  exact h.symm

theorem BIn_eq : d.BIn ρ₀ p = G.phase.B p θ := by
  have h := d.linear_B (chart_mem_maximalAtlas (0 : Space)) (H.domain hp) (mem_univ _)
  rw [linear_space,H.B_eq hp] at h
  exact h.symm

theorem bIn_eq : d.bIn ρ₀ p = G.phase.b p θ :=
  (d.bIn_eq (chart_mem_maximalAtlas (0 : Space)) (H.domain hp) (mem_univ _)).trans (H.b_eq hp)

theorem projIn_eq : d.projIn ρ₀ p = G.phase.proj p θ := by
  refine ContinuousLinearMap.ext fun X => ?_
  change X + d.metricIn ρ₀ p (d.TIn ρ₀ p) X • d.TIn ρ₀ p -
    d.metricIn ρ₀ p ((0:ℝ),d.VIn ρ₀ p) X • ((0:ℝ),d.VIn ρ₀ p) = _
  have hs := (G.phase.laws (θ := θ) hp (mem_univ θ)).symm
  rw [H.metric_eq hp,H.TIn_eq hp,H.VIn_eq hp]
  change _ = X + G.slab.metric p X (G.slab.T p) • G.slab.T p -
    G.slab.metric p X (G.phase.N p θ) • G.phase.N p θ
  rw [show G.slab.metric p X (G.slab.T p) = G.slab.metric p (G.slab.T p) X from hs _ _,
    show G.slab.metric p X (G.phase.N p θ) = G.slab.metric p (G.phase.N p θ) X from hs _ _]

/-- Fields which agree on the closed slab have the same covariant derivative. -/
theorem cov_eq {Y Y' : ℝ × Space → ℝ × Space} (h : ∀ q : ℝ × Space, q.1 ∈ Icc 0 S → Y q = Y' q) :
    d.covIn ρ₀ Y p = G.slab.cov p Y' := by
  have hq : p ∈ 𝓒 := ⟨hp,mem_univ _⟩
  have h₁ : EqOn Y Y' 𝓒 := fun q hq => h q hq.1
  have h₂ : rep (chartAt Space p.2) Y' = Y' := by
    funext z
    change frame (chartAt Space p.2) (z.1,z.2) (Y' (z.1,z.2)) = Y' z
    rw [frame_space]
    rfl
  rw [ClosedData.covIn,H.connection_eq hp,fderivWithin_congr h₁ (h₁ hq),h₁ hq,
    NormalSlab.cov,NormalSlab.covIn,h₂]
  rfl

omit H in
theorem diff_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f f' : ℝ × Space → F}
    (h : ∀ q : ℝ × Space, q.1 ∈ Icc 0 S → f q = f' q) :
    fderivWithin ℝ f 𝓒 p = diff (Time.Domain.closedInterval G.pos) f' p :=
  fderivWithin_congr (fun q hq => h q hq.1) (h p hp)

theorem second_eq {Y Y' : ℝ × Space → ℝ × Space}
    (h : ∀ q : ℝ × Space, q.1 ∈ Icc 0 S → Y q = Y' q) :
    d.secondIn ρ₀ Y p = (G.slab.metric p).bilinearComp ((G.slab.cov p Y').comp (G.phase.proj p θ))
      (G.phase.proj p θ) := by
  rw [ClosedData.secondIn,H.metric_eq hp,H.cov_eq hp h,H.projIn_eq hp]

theorem chi_eq : d.chiIn ρ₀ p = (G.phase.jet p θ).chi :=
  H.second_eq hp fun _ hq => H.LIn_eq hq

theorem kappa_eq : d.kappaIn ρ₀ p = (G.phase.jet p θ).kappa := by
  rw [ClosedData.kappaIn,H.metric_eq hp,H.cov_eq hp fun _ hq => H.TIn_eq hq,H.VIn_eq hp,
    H.projIn_eq hp]
  rfl

theorem dP_eq {f f' : ℝ × Space → ℝ} (h : ∀ q : ℝ × Space, q.1 ∈ Icc 0 S → f q = f' q) :
    d.dPIn ρ₀ f p = G.phase.gradP θ f' p := by
  rw [ClosedData.dPIn,H.projIn_eq hp,diff_eq (G := G) hp h]
  rfl

theorem v_eq : d.vIn ρ₀ p = (G.phase.jet p θ).v :=
  H.dP_eq hp (f' := G.phase.logn) fun q hq => congrArg Real.log (H.lapse q hq)

theorem kappaBar_eq : d.kappaBarIn ρ₀ p = (G.phase.jet p θ).U := by
  rw [ClosedData.kappaBarIn,Pi.sub_apply,H.kappa_eq hp,H.v_eq hp]
  rfl

theorem zeta_eq : d.zetaIn ρ₀ p = (G.phase.jet p θ).zeta := by
  rw [ClosedData.zetaIn,Pi.add_apply,H.kappa_eq hp,
    H.dP_eq hp (f := Real.log ∘ d.bIn ρ₀) (f' := G.phase.logb θ)
      fun q hq => congrArg Real.log (H.bIn_eq hq)]
  rfl

theorem tau_eq : d.tauIn ρ₀ p = PhaseSlab.tau G.phase p θ := by
  have h := G.phase.laws (θ := θ) hp (mem_univ θ)
  rw [ClosedData.tauIn,H.metric_eq hp,H.chi_eq hp]
  exact traceL_inverse h.invertible h.symm _

theorem dtau_eq : d.dPIn ρ₀ (d.tauIn ρ₀) p =
    G.phase.gradP θ (fun q => PhaseSlab.tau G.phase q θ) p :=
  H.dP_eq hp fun _ hq => H.tau_eq hq

/-- The curvature tensors agree. -/
theorem curvature_eq (u v x y : ℝ × Space) :
    Bel.value (d.tensorIn ρ₀ p) u v x y = G.slab.four p u v x y := by
  have hq : p ∈ 𝓒 := ⟨hp,mem_univ _⟩
  have h₁ : EqOn (d.Γ ρ₀) G.conn 𝓒 := fun q hq => H.connection_eq hq.1
  rw [ClosedData.tensorIn_apply,ClosedData.curvatureOpIn,H.metric_eq hp,
    fderivWithin_congr h₁ (h₁ hq),h₁ hq]
  rfl

omit H hp in
private theorem value_ext {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {T T' : Tensor V 0 4}
    (he : ∀ x y u w, Bel.value T x y u w = Bel.value T' x y u w) : T = T' := by
  refine (Tensor.covariantEquiv V 4).injective (MultilinearMap.ext fun m => ?_)
  have hm : m = ![m 0,m 1,m 2,m 3] := by funext a; fin_cases a <;> rfl
  rw [hm]
  exact he _ _ _ _

theorem cutCurvature_eq : d.cutCurvature p = G.slab.curv p := by
  refine value_ext (V := ℝ × Space) fun x y u w => ?_
  refine (d.cutCurvature_in_chart (chart_mem_maximalAtlas (0 : Space)) ⟨hp,mem_univ _⟩
    (mem_univ _) x y u w).trans ?_
  refine Eq.trans ?_ (G.slab.value_curv _ x y u w).symm
  refine Eq.trans ?_ (H.curvature_eq hp x y u w)
  exact congr (congr (congr (congrArg (Bel.value (d.tensorIn ρ₀ p))
    (linear_space _ x)) (linear_space _ y)) (linear_space _ u)) (linear_space _ w)

theorem flat_eq (hd : p ∈ d.domain) : d.flat p hd = G.slab.flat p := by
  refine LinearEquiv.ext fun u => LinearMap.ext fun w => ?_
  refine (d.flat_apply p hd u w).trans ?_
  rw [H.lapse p hp,H.slices _ hp]
  exact ((flat_apply (D := G.slab) hp u w).trans (PhaseSlab.metric_slice G.slab u w)).symm

/-- The dual curvature `σ` for the same orientation. -/
theorem sigma_eq (hd : p ∈ d.domain) {o : Orientation ℝ (ℝ × Space) Slot}
    (ho : o = G.o.fibre p) :
    letI := tangent_finite 𝓘(ℝ,Space) p.2
    Contraction.scalar (d.screen p hd)
      (Bel.leftDual (d.screen p hd).flat o (d.cutCurvature p)) = G.phase.sigma G.o p θ := by
  have hB : d.T p - d.V p = G.phase.B p θ := H.B_eq hp
  have hL : d.T p + d.V p = G.phase.L p θ := H.L_eq hp
  have hF : (d.flat p hd : (ℝ × Space) ≃ₗ[ℝ] Dual ℝ (ℝ × Space)) = G.slab.flat p :=
    H.flat_eq hp hd
  have hR : (d.cutCurvature p : Tensor (ℝ × Space) 0 4) = G.slab.curv p := H.cutCurvature_eq hp
  change (1/4) * Bel.value (V := ℝ × Space) (Bel.leftDual (V := ℝ × Space) (d.flat p hd) o
    (d.cutCurvature p)) (d.T p - d.V p) (d.T p + d.V p) (d.T p - d.V p) (d.T p + d.V p) = _
  rw [hB,hL,hR,hF,ho]
  rfl

end Realizes

end Curvature.Optical.MassiveShear.Prefix
