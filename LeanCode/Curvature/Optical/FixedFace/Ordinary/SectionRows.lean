import Curvature.Optical.FixedFace.Ordinary.Rows

/-!
# Section, mass and lapse rows in screen components

For `st:first-optical:fixed-ordinary:energy`. The traced Riccati row, the mass row, the divergences
of `χ̂` and ζ, the curl of ζ and the equations of b and `B b-bν` at interior points of the slab.
The curl comes from the antisymmetric part of the incoming row and the first Bianchi identity.
-/

open Filter Function Set Module Manifold IsManifold TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Optical.FixedFace.Charts

open AngularGeometry (one one_apply two two_apply)
open AngularGeometry.NormalSlab
open Bel (ChartPoint ChartSpace)
open Chart (Form)
open Projection
open Tensor (oneFormEquiv)
open scoped NormalFoliation

local notation "𝓐" => 𝓘(ℝ,ℝ × ChartSpace)
local notation "β₀" => Module.finBasis ℝ (ℝ × ChartSpace)

variable {S Λ η K : ℝ} {B : Lapse.Data S Λ η} (C : Charts B K) (q : Interior B)
  {f : Fin 2 → ChartSpace} (hf : ScreenPair (B.g (slabPoint q)) (V B C.U (slabPoint q)) f)

local notation "𝔭" => slabPoint q
local notation "χ" => C.nullForm (slabPoint q)
local notation "χb" => C.incomingForm (slabPoint q)
local notation "χh" => C.shearHat (slabPoint q)
local notation "𝓛" => L B C.U (slabPoint q)
local notation "𝓑" => Lbar B C.U (slabPoint q)

/-- The first Bianchi identity in the four slot form. -/
private theorem cyclic {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {g : ∀ p : M, TangentSpace 𝓘(ℝ,E) p →L[ℝ] TangentSpace 𝓘(ℝ,E) p →L[ℝ] ℝ}
    (hg : SmoothMetric 𝓘(ℝ,E) g) {p : M} (x y z w : TangentSpace 𝓘(ℝ,E) p) :
    hg.four p x y z w + hg.four p y z x w + hg.four p z x y w = 0 := by
  rw [hg.four_swap_last x y z w,hg.four_swap_last y z x w,hg.four_swap_last z x y w,
    hg.lower_mixed,hg.lower_mixed,hg.lower_mixed,← neg_add,← neg_add,
    ← add_apply,← add_apply,← map_add,← map_add,hg.first_bianchi,map_zero,zero_apply,neg_zero]

/-- The scalar curvature component ρ. -/
def rhoValue (p : ChartPoint) : ℝ :=
  B.four p (Lbar B C.U p) (L B C.U p) (Lbar B C.U p) (L B C.U p) / 4

theorem signed_rho : C.signed.rho q = C.rhoValue 𝔭 := by
  rw [Negative.rho,interior_four,signed_L,signed_B]
  rfl

theorem dtau_on_pair (i : Fin 2) (hi : B.g 𝔭 (V B C.U 𝔭) (f i) = 0) :
    oneFormEquiv _ (C.signed.screen.dP C.signed.tau q) ((0,f i) : ChartPoint) =
      B.dx C.tau 𝔭 (f i) := by
  rw [ScreenField.dP_apply,signed_proj]
  have h : orth (B.g 𝔭) (V B C.U 𝔭) (f i) = f i := C.orth_fix hi
  refine (congrArg (fun v => mvfderiv 𝓐 C.signed.tau q ((0,v) : ChartPoint)) h).trans ?_
  rw [show C.signed.tau = fun q => C.tau (slabPoint q) from funext C.signed_tau]
  exact interior_diff C.tau_smooth q _

include hf

/-- The square of the trace free shear in components. -/
theorem shear_square : C.signed.screen.normSq C.signed.chiHat q =
    ∑ i, ∑ j, χh (f i) (f j) ^ 2 := by
  letI := tangent_finite 𝓐 q
  obtain ⟨e,hb,he⟩ := C.signed_basis q hf
  refine (C.signed.screen.pair_sum (mem_univ q) he C.signed.chiHat C.signed.chiHat).trans ?_
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hb,hb,(C.shears_on_pair q hf i j).1,sq]

/-- The traced Riccati row. -/
theorem row_trace : fderivWithin ℝ C.tau (Lapse.slab S) 𝔭 𝓛 =
    -(C.tau 𝔭)^2 / 2 - (∑ i, ∑ j, χh (f i) (f j) ^ 2) - C.deltaMinus 𝔭 * C.tau 𝔭 := by
  have h := (C.signed.signed_riccati β₀ (mem_univ q)).2
  rw [interior_act C.tau_smooth C.signed_tau q (C.signed_L q),C.shear_square q hf,signed_tau,
    signed_d] at h
  exact h

theorem covector_pair (F G : Tensor.Field (ℝ × ChartSpace) (Interior B) 0 1) :
    C.signed.screen.pair F G q = ∑ i, oneFormEquiv _ (F q) ((0,f i) : ChartPoint) *
      oneFormEquiv _ (G q) ((0,f i) : ChartPoint) := by
  letI := tangent_finite 𝓐 q
  obtain ⟨e,hb,he⟩ := C.signed_basis q hf
  rw [pair_covectors C.signed.screen (mem_univ q) he]
  exact Finset.sum_congr rfl fun i _ => by rw [hb]

theorem form_pair (F G : Tensor.Field (ℝ × ChartSpace) (Interior B) 0 2) :
    letI := tangent_finite 𝓐 q
    C.signed.screen.pair F G q = ∑ i, ∑ j,
      Optical.bilinear (F q) ((0,f i) : ChartPoint) ((0,f j) : ChartPoint) *
        Optical.bilinear (G q) ((0,f i) : ChartPoint) ((0,f j) : ChartPoint) := by
  letI := tangent_finite 𝓐 q
  obtain ⟨e,hb,he⟩ := C.signed_basis q hf
  rw [C.signed.screen.pair_sum (mem_univ q) he]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hb,hb]

/-- The mass row. -/
theorem row_mass : fderivWithin ℝ C.mass (Lapse.slab S) 𝔭 𝓛 + C.tau 𝔭 * C.mass 𝔭 =
    2 * (∑ i, (-C.kappaBar 𝔭 (f i) - C.zeta 𝔭 (f i)) * B.dx C.tau 𝔭 (f i)) -
      2 * (∑ i, ∑ j, χh (f i) (f j) *
        C.nablaP (fun y => two (C.shearHat y)) 𝔭 𝓑 ![f i,f j]) +
      2 * C.deltaPlus 𝔭 * (∑ i, ∑ j, χh (f i) (f j) ^ 2) -
      C.tau 𝔭 * (2 * C.rhoValue 𝔭 + (2 * (∑ i, C.kappa 𝔭 (f i) * C.kappa 𝔭 (f i)) +
        4 * (∑ i, C.kappa 𝔭 (f i) * C.zeta 𝔭 (f i)) -
        2 * ∑ i, (C.kappa 𝔭 (f i) + C.zeta 𝔭 (f i)) * acceleration B 𝔭 (f i))) := by
  letI := tangent_finite 𝓐 q
  have hF (i) := C.fields_on_pair q hf i i
  have h₁ (i) : oneFormEquiv _ ((C.signed.zetaBar - C.signed.zeta) q) ((0,f i) : ChartPoint) =
      -C.kappaBar 𝔭 (f i) - C.zeta 𝔭 (f i) := by
    rw [Pi.sub_apply,map_sub,LinearMap.sub_apply,Negative.zetaBar,Pi.neg_apply,map_neg,
      LinearMap.neg_apply,(hF i).2.2.2.2.2,(hF i).2.2.2.2.1]
  have h₂ (i) : oneFormEquiv _ ((C.signed.kappa + C.signed.zeta) q) ((0,f i) : ChartPoint) =
      C.kappa 𝔭 (f i) + C.zeta 𝔭 (f i) := by
    rw [Pi.add_apply,map_add,LinearMap.add_apply,(hF i).2.2.2.2.2,(hF i).2.2.1]
  have h := C.signed.mass_transport β₀ (mem_univ q)
  rw [interior_act C.mass_smooth C.signed_mu q (C.signed_L q),
    C.signed.screenNorm_sq (mem_univ q),C.shear_square q hf,signed_tau,signed_mu,signed_nu,
    signed_rho,Negative.quadratic,ScreenField.normSq,C.covector_pair q hf,C.covector_pair q hf,
    C.covector_pair q hf,C.covector_pair q hf,C.form_pair q hf] at h
  simp only [h₁,h₂,C.dtau_on_pair q _ (hf.normal _),(hF _).2.2.1,(hF _).2.2.2.1,
    (hF _).2.2.2.2.2,(C.shears_on_pair q hf _ _).1,
    C.two_on_pair q hf (C.signed.phase.isForm_chiHat β₀) C.chiHat_represents C.shearHat_smooth
      C.signed_B] at h
  exact h

/-- Values of the section derivative of a screen tensor. -/
theorem section_derivative {r : ℕ} (F : Tensor.Field (ℝ × ChartSpace) (Interior B) 0 r) (i : Fin 2)
    (w : Fin r → ChartPoint) :
    value (C.signed.screen.screenDerivative β₀ F q) (Fin.cons ((0,f i) : ChartPoint) w) =
      value (C.signed.screen.derivative β₀ (fun _ => ((0,f i) : ChartPoint)) F q) w := by
  letI := tangent_finite 𝓐 q
  have hx : ((0,f i) : ChartPoint) ∈ (C.signed.screen.fibre q).plane :=
    (C.signed_screen q _).mpr ⟨rfl,hf.normal i⟩
  rw [← C.signed.screen.screenDerivative_apply β₀ F (p := q)
    (fun _ => ((0,f i) : ChartPoint)) hx]
  exact (value_insert (C.signed.screen.screenDerivative β₀ F q) ((0,f i) : ChartPoint) w).symm

/-- The Codazzi row. -/
theorem row_codazzi (i : Fin 2) :
    ∑ l, C.nablaP (fun y => two (C.shearHat y)) 𝔭 (0,f l) ![f l,f i] =
      B.dx C.tau 𝔭 (f i) / 2 - B.four 𝔭 (0,f i) 𝓛 𝓑 𝓛 / 2 + C.tau 𝔭 * C.kappa 𝔭 (f i) -
        ∑ l, χ (f i) (f l) * C.kappa 𝔭 (f l) := by
  letI := tangent_finite 𝓐 q
  obtain ⟨e,hb,he⟩ := C.signed_basis q hf
  have hd (l) : C.nablaP (fun y => two (C.shearHat y)) 𝔭 (0,f l) ![f l,f i] =
      value (C.signed.screen.screenDerivative β₀ C.signed.chiHat q)
        ![(e l).val,(e l).val,(e i).val] := by
    rw [hb,hb]
    refine (Eq.trans (C.section_derivative q hf C.signed.chiHat l
      ![((0,f l) : ChartPoint),((0,f i) : ChartPoint)]) ?_).symm
    rw [value_two]
    exact C.two_on_pair q hf (C.signed.phase.isForm_chiHat β₀) C.chiHat_represents
      C.shearHat_smooth (Z' := fun _ => (0,f l)) (fun _ => rfl) l i
  have hk (l) : oneFormEquiv _ (C.signed.kappa q) ((0,f l) : ChartPoint) = C.kappa 𝔭 (f l) :=
    (C.fields_on_pair q hf l l).2.2.1
  refine (Finset.sum_congr rfl fun l _ => hd l).trans
    ((C.signed.div_chiHat β₀ (mem_univ q) he i).trans ?_)
  rw [C.signed.beta_apply,dot_components C.signed.screen (mem_univ q) he]
  simp only [hb,C.dtau_on_pair q _ (hf.normal _),(C.fields_on_pair q hf _ _).1,hk,
    interior_four,signed_L,signed_B,signed_tau]

/-- The entries of the section gradient of ζ. -/
theorem gradient_on_pair (i j : Fin 2) : letI := tangent_finite 𝓐 q
    Optical.bilinear (C.signed.torsionGradient β₀ q) ((0,f i) : ChartPoint)
      ((0,f j) : ChartPoint) = C.nablaP (fun y => one (C.zeta y)) 𝔭 (0,f i) ![f j] := by
  letI := tangent_finite 𝓐 q
  have hx : ((0,f i) : ChartPoint) ∈ (C.signed.screen.fibre q).plane :=
    (C.signed_screen q _).mpr ⟨rfl,hf.normal i⟩
  exact (C.signed.screen.gradient_apply β₀ C.signed.zeta (p := q)
    (fun _ => ((0,f i) : ChartPoint)) hx ((0,f j) : ChartPoint)).trans
      (C.one_on_pair q hf (C.signed.isForm_zeta β₀) C.zeta_represents C.zeta_smooth
        (Z' := fun _ => (0,f i)) (fun _ => rfl) j)

/-- The torsion divergence row. -/
theorem row_divergence :
    ∑ l, C.nablaP (fun y => one (C.zeta y)) 𝔭 (0,f l) ![f l] =
      C.mass 𝔭 / 2 - C.rhoValue 𝔭 + (∑ i, ∑ j, χ (f i) (f j) * χb (f i) (f j)) / 2 -
        ∑ i, C.zeta 𝔭 (f i) * C.zeta 𝔭 (f i) := by
  letI := tangent_finite 𝓐 q
  obtain ⟨e,hb,he⟩ := C.signed_basis q hf
  have h := C.signed.div_zeta β₀ (mem_univ q)
  have hd : C.signed.divZeta β₀ q =
      ∑ l, C.nablaP (fun y => one (C.zeta y)) 𝔭 (0,f l) ![f l] :=
    (C.signed.screen.trace_sum (mem_univ q) he (C.signed.torsionGradient β₀)).trans
      (Finset.sum_congr rfl fun l _ => by rw [hb,C.gradient_on_pair q hf])
  rw [hd,signed_mu,signed_rho,C.form_pair q hf,C.signed.screenNorm_sq (mem_univ q),
    ScreenField.normSq,C.covector_pair q hf] at h
  simp only [(C.fields_on_pair q hf _ _).1,C.chiBar_on_pair q hf] at h
  have hz (l) : oneFormEquiv _ (C.signed.zeta q) ((0,f l) : ChartPoint) = C.zeta 𝔭 (f l) :=
    (C.fields_on_pair q hf l l).2.2.2.2.2
  simp only [hz] at h
  exact h

/-- The torsion curl row. -/
theorem row_curl (i j : Fin 2) :
    2 * (C.nablaP (fun y => one (C.zeta y)) 𝔭 (0,f i) ![f j] -
        C.nablaP (fun y => one (C.zeta y)) 𝔭 (0,f j) ![f i]) =
      (∑ l, χb (f i) (f l) * χ (f l) (f j)) - (∑ l, χb (f j) (f l) * χ (f l) (f i)) +
        B.four 𝔭 (0,f i) (0,f j) 𝓑 𝓛 := by
  letI := tangent_finite 𝓐 q
  obtain ⟨e,hb,he⟩ := C.signed_basis q hf
  have h₁ := C.signed.incoming_apply β₀ (mem_univ q) (e i) (e j)
  have h₂ := C.signed.incoming_apply β₀ (mem_univ q) (e j) (e i)
  rw [C.signed.B_chi_symm β₀ (mem_univ q) (e j) (e i)] at h₂
  have hP (i j) : Optical.bilinear (C.signed.incomingProduct q) (e i).val (e j).val =
      ∑ l, χb (f i) (f l) * χ (f l) (f j) := by
    refine (C.signed.screen.orderedProduct_sum (mem_univ q) C.signed.chiBar C.signed.chi he
      (e i) (e j)).trans (Finset.sum_congr rfl fun l _ => ?_)
    rw [hb,hb,hb,C.chiBar_on_pair q hf,(C.fields_on_pair q hf l j).1]
  have hQ (i j) : Optical.bilinear (C.signed.torsionSquare q) (e i).val (e j).val =
      C.zeta 𝔭 (f i) * C.zeta 𝔭 (f j) := by
    refine (C.signed.screen.outer_apply C.signed.zeta C.signed.zeta (e i) (e j)).trans ?_
    rw [hb,hb,(C.fields_on_pair q hf i i).2.2.2.2.2,(C.fields_on_pair q hf j j).2.2.2.2.2]
  have hI (i j) : Optical.bilinear (C.signed.incomingCurvature q) (e i).val (e j).val =
      B.four 𝔭 𝓑 (0,f i) (0,f j) 𝓛 := by
    refine (C.signed.incomingCurvature_apply (e i) (e j)).trans ?_
    rw [hb,hb,interior_four,signed_B,signed_L]
  have hs : χ (f j) (f i) = χ (f i) (f j) := by
    have h := C.signed.phase.chi_symm (mem_univ q) (e j) (e i)
    rw [hb,hb] at h
    exact (C.fields_on_pair q hf j i).1.symm.trans (h.trans (C.fields_on_pair q hf i j).1)
  have hc := cyclic B.product.ambient.smooth (p := q) 𝓑 ((0,f i) : ChartPoint)
    ((0,f j) : ChartPoint) 𝓛
  have ha := B.product.ambient.smooth.four_swap_first (p := q) ((0,f j) : ChartPoint) 𝓑
    ((0,f i) : ChartPoint) 𝓛
  simp only [interior_four] at hc ha
  rw [hP,hQ,hI,hb,hb,C.gradient_on_pair q hf,(C.fields_on_pair q hf i j).1] at h₁
  rw [hP,hQ,hI,hb,hb,C.gradient_on_pair q hf,(C.fields_on_pair q hf j i).1,hs] at h₂
  linarith only [h₁,h₂,hc,ha]

/-! ## The lapse rows -/

omit hf in
/-- The transport row of b. -/
theorem row_lapse : fderivWithin ℝ (b B C.U) (Lapse.slab S) 𝔭 𝓛 =
    -b B C.U 𝔭 * C.deltaMinus 𝔭 := by
  have h := C.signed.L_b (mem_univ q)
  rwa [interior_act C.b_contDiff C.signed_b q (C.signed_L q),signed_b,signed_d] at h

/-- The section gradient of b. -/
theorem row_lapse_gradient (i : Fin 2) : B.dx (b B C.U) 𝔭 (f i) =
    b B C.U 𝔭 * (C.zeta 𝔭 (f i) - C.kappa 𝔭 (f i)) := by
  have hF := C.fields_on_pair q hf i i
  have h : oneFormEquiv (TangentSpace 𝓐 q) (C.signed.screen.dP C.signed.b q)
      ((0,f i) : ChartPoint) = b B C.U 𝔭 * (C.zeta 𝔭 (f i) - C.kappa 𝔭 (f i)) := by
    rw [C.signed.dP_b (mem_univ q),map_smul,LinearMap.smul_apply,map_sub,LinearMap.sub_apply,
      hF.2.2.2.2.2,hF.2.2.1,signed_b,smul_eq_mul]
  refine Eq.trans ?_ h
  rw [ScreenField.dP_apply,signed_proj]
  have ho : orth (B.g 𝔭) (V B C.U 𝔭) (f i) = f i := C.orth_fix (hf.normal i)
  refine Eq.trans ?_ (congrArg (fun v => mvfderiv 𝓐 C.signed.b q ((0,v) : ChartPoint)) ho).symm
  rw [show C.signed.b = fun q => b B C.U (slabPoint q) from funext C.signed_b]
  exact (interior_diff C.b_contDiff q _).symm

/-- The transport row of `B b-bν`. -/
theorem row_symbol : fderivWithin ℝ (fun p => C.incomingLapse p - b B C.U p * C.deltaPlus p)
    (Lapse.slab S) 𝔭 𝓛 = -2 * b B C.U 𝔭 * (C.rhoValue 𝔭 +
      ∑ i, C.zeta 𝔭 (f i) * (C.zeta 𝔭 (f i) + 2 * C.kappaBar 𝔭 (f i))) := by
  have h := C.signed.L_qb (mem_univ q)
  have hq (q) : C.signed.qb q = C.incomingLapse (slabPoint q) -
      b B C.U (slabPoint q) * C.deltaPlus (slabPoint q) := by
    rw [Negative.qb,Pi.sub_apply,Pi.mul_apply,signed_Bb,signed_b,signed_nu]
  rw [interior_act (C.incomingLapse_smooth.sub (C.b_contDiff.mul C.deltaPlus_smooth)) hq q
    (C.signed_L q),C.covector_pair q hf,signed_b,signed_rho] at h
  have hz (i) : oneFormEquiv _ ((C.signed.zeta + (2:ℝ) • C.signed.kappaBar) q)
      ((0,f i) : ChartPoint) = C.zeta 𝔭 (f i) + 2 * C.kappaBar 𝔭 (f i) := by
    rw [Pi.add_apply,map_add,LinearMap.add_apply,Pi.smul_apply,map_smul,LinearMap.smul_apply,
      (C.fields_on_pair q hf i i).2.2.2.2.2,(C.fields_on_pair q hf i i).2.2.2.2.1,smul_eq_mul]
  simp only [hz] at h
  have hz' (i) : oneFormEquiv _ (C.signed.zeta q) ((0,f i) : ChartPoint) = C.zeta 𝔭 (f i) :=
    (C.fields_on_pair q hf i i).2.2.2.2.2
  simp only [hz'] at h
  exact h

end Curvature.Optical.FixedFace.Charts
