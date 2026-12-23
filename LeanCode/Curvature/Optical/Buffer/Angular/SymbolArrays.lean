import Curvature.Optical.Buffer.Angular.JointArrays

/-!
# The arrays of `J`, `χ` and `τ`

For steps 1 to 3 of `st:a19-angular-symbol:global`. In the angle independent frame the spatial
gradients of the arrays of `J_ω` and `χ_ω` have the lengths `|∇(J_ω)_fr|` and `|∇χ_fr|`, and their
angular differentials are bounded by `|d_ωJ|` and `|d_ωχ|`. The trace of `χ_ω` in the frame is
`τ_ω`, so its increments and its angular differential cost a factor `√3`.
-/

open Filter IsManifold Module Set Manifold
open scoped ContDiff Manifold Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Optical.Buffer

open Angular (Space Sphere planeAt)
open AngularGeometry AngularGeometry.NormalSlab
open Chart (Form Lin)
open Dispersive (angularD angularD_of_line)
open Initial.CapArea (project)
open PhaseSlab (angularD_clm joint_evaluation joint_normal_pair joint_time planeBasis tau)

/-- The expansion of a slice vector in the frame. -/
theorem SliceFrame.expand {J : Time.Domain} {D : NormalSlab J Space Space} (F : SliceFrame D)
    {p : ℝ × Space} (hp : p.1 ∈ J.carrier) (v : Space) :
    v = ∑ i, D.slice p v (F.E i p) • F.E i p := by
  obtain ⟨c,hc,ho⟩ := F.exists_basis_at hp
  conv_lhs => rw [← c.sum_repr v]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← ho.coord v i,hc]
  rfl

/-- The diagonal of a square array is bounded by its square sum. -/
theorem trace_sq_le (a : Fin 3 × Fin 3 → ℝ) : (∑ i, a (i,i)) ^ 2 ≤ 3 * ∑ i, a i ^ 2 := by
  have h1 : (∑ i, a (i,i)) ^ 2 ≤ 3 * ∑ i, a (i,i) ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin 3)))
      (f := fun i => a (i,i))
    simpa using h
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [Fintype.sum_prod_type]
  exact Finset.sum_le_sum fun i _ =>
    Finset.single_le_sum (f := fun j => a (i,j) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

namespace BufferSlab

variable {S Λ : ℝ} (B : BufferSlab S Λ) (F : SliceFrame B.slab)

/-- The component `g(N_ω,E_i)`. -/
def unitEntry (i : Fin 3) (p : ℝ × Space) (θ : Sphere) : ℝ := B.slab.slice p (B.N p θ) (F.E i p)

/-- The array `(J_ω)_fr`. -/
def slotArray (p : ℝ × Space) (θ : Sphere) : EuclideanSpace ℝ (Fin 3 × Fin 3) :=
  WithLp.toLp 2 fun i => B.frameEntry F θ i.1 i.2 p

/-- The array `χ_fr`. -/
def nullArray (p : ℝ × Space) (θ : Sphere) : EuclideanSpace ℝ (Fin 3 × Fin 3) :=
  WithLp.toLp 2 fun i => B.shearEntry F θ i.1 i.2 p

/-- The expansion as an array with one entry. -/
def tauArray (p : ℝ × Space) (θ : Sphere) : EuclideanSpace ℝ Unit :=
  WithLp.toLp 2 fun _ => tau B.phase p θ

/-! ### Smoothness -/

theorem unitEntry_time (i : Fin 3) {t : ℝ} (ht : t ∈ Icc 0 S) :
    ContMDiff (𝓘(ℝ,Space).prod (𝓡 2)) 𝓘(ℝ,ℝ) ∞
      fun z : Space × Sphere => B.unitEntry F i (t,z.1) z.2 := by
  refine (joint_time (joint_normal_pair (P := B.phase) (F.smooth i)) (t := t) ht).congr fun z => ?_
  rw [PhaseSlab.metric_slice]
  change _ = -(B.slab.n (t,z.1))^2 * 0 * 0 + _
  rw [mul_zero,zero_add]
  rfl

variable {p : ℝ × Space} (hp : p.1 ∈ Icc 0 S)

include hp in
/-- `g(J_ωe_k,E_i) = d_ωn_i[P_ωe_k] + ω_kn_i` for `n_i = g(N_ω,E_i)`. -/
theorem frameEntry_unit (θ : Sphere) (i k : Fin 3) : B.frameEntry F θ i k p =
    angularD (B.unitEntry F i p) θ (project θ (EuclideanSpace.single k 1)) +
      ⟪(θ : Space),EuclideanSpace.single k 1⟫ * B.unitEntry F i p θ := by
  have h := angularD_clm ((B.slab.slice p).flip (F.E i p))
    (PhaseSlab.normal_smooth B.phase hp (mem_univ θ)) (project θ (EuclideanSpace.single k 1))
  rw [frameEntry,normalColumn_apply,map_add,map_smul,add_apply,smul_apply]
  exact congrArg (· + ⟪(θ : Space),EuclideanSpace.single k 1⟫ * B.unitEntry F i p θ) h.symm

theorem frameEntry_time (i k : Fin 3) {t : ℝ} (ht : t ∈ Icc 0 S) :
    ContMDiff (𝓘(ℝ,Space).prod (𝓡 2)) 𝓘(ℝ,ℝ) ∞
      fun z : Space × Sphere => B.frameEntry F z.2 i k (t,z.1) := by
  have h := B.unitEntry_time F i ht
  have h1 : ContMDiff (𝓘(ℝ,Space).prod (𝓡 2)) 𝓘(ℝ,ℝ) ∞
      fun z : Space × Sphere => ⟪(z.2 : Space),EuclideanSpace.single k (1:ℝ)⟫ :=
    ((contDiff_id.inner ℝ contDiff_const).contMDiff).comp
      ((contMDiff_coe_sphere (n := 2)).comp contMDiff_snd)
  exact ((PhaseSlab.project_smooth h (EuclideanSpace.single k 1)).add (h1.mul h)).congr
    fun z => B.frameEntry_unit F ht z.2 i k

theorem shearEntry_time (i j : Fin 3) {t : ℝ} (ht : t ∈ Icc 0 S) :
    ContMDiff (𝓘(ℝ,Space).prod (𝓡 2)) 𝓘(ℝ,ℝ) ∞
      fun z : Space × Sphere => B.shearEntry F z.2 i j (t,z.1) := by
  let c : Fin 2 → Fin 3 := ![i,j]
  exact joint_time (joint_evaluation (P := B.phase) (MassiveShear.chi_screen B.phase).smooth
    (Y := fun a q => ((0:ℝ),F.E (c a) q)) fun a => F.smooth (c a)) ht

theorem slotArray_slab : SlabArray S (B.slotArray F) :=
  .of_entries (fun i θ => (B.frameEntry_contDiff F θ i.1 i.2).continuousOn)
    fun i _ ht => (B.frameEntry_time F i.1 i.2 ht).of_le (by simp)

theorem nullArray_slab : SlabArray S (B.nullArray F) :=
  .of_entries (fun i θ => (B.shearEntry_contDiff F θ i.1 i.2).continuousOn)
    fun i _ ht => (B.shearEntry_time F i.1 i.2 ht).of_le (by simp)

theorem tauArray_slab : SlabArray S B.tauArray :=
  .of_entries (fun _ θ => (tau_contDiff B.phase θ).continuousOn)
    fun _ _ ht => (joint_time (PhaseSlab.joint_tau B.phase) ht).of_le (by simp)

/-! ### Lengths of the derivatives -/

theorem slotArray_grad (θ : Sphere) : gradSize B (B.slotArray F) θ = B.slopeJ F θ := rfl

theorem nullArray_grad (θ : Sphere) : gradSize B (B.nullArray F) θ = B.slopeChi F θ := rfl

theorem tauArray_grad (θ : Sphere) : gradSize B B.tauArray θ =
    fun p => B.slab.length p (B.slab.grad p fun q => tau B.phase q θ) :=
  funext fun _ => congrArg Real.sqrt (Fintype.sum_unique _)

include hp

theorem normalColumn_angle (k : Fin 3) :
    ContMDiff (𝓡 2) 𝓘(ℝ,Space) ∞ fun ν : Sphere => B.normalColumn ν k p := by
  have h : ContMDiff (𝓡 2) 𝓘(ℝ,Space) ∞ (B.N p) := fun ν =>
    PhaseSlab.normal_smooth B.phase hp (mem_univ ν)
  have h1 : ContMDiff (𝓘(ℝ,Space).prod (𝓡 2)) 𝓘(ℝ,Space) ∞ fun z : Space × Sphere => B.N p z.2 :=
    h.comp contMDiff_snd
  have h2 : ContMDiff (𝓡 2) 𝓘(ℝ,ℝ) ∞
      fun ν : Sphere => ⟪(ν : Space),EuclideanSpace.single k (1:ℝ)⟫ :=
    ((contDiff_id.inner ℝ contDiff_const).contMDiff).comp (contMDiff_coe_sphere (n := 2))
  exact ((PhaseSlab.project_smooth h1 (EuclideanSpace.single k 1)).comp
    (contMDiff_const (c := (0:Space)).prodMk contMDiff_id)).add (h2.smul h)

theorem slotArray_angle (θ : Sphere) : angleSize (B.slotArray F) θ p ≤ B.turnJ θ p := by
  refine (angleSize_le fun i => ?_).trans_eq (congrArg Real.sqrt ?_)
  · exact (((B.frameEntry_time F i.1 i.2 hp).comp
      (contMDiff_const.prodMk contMDiff_id)).of_le (by simp)) θ
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [F.slice_square hp]
  refine Finset.sum_congr rfl fun i _ => congrArg (· ^ 2) ?_
  exact angularD_clm ((B.slab.slice p).flip (F.E i p)) (B.normalColumn_angle hp k θ)
    (planeBasis θ a)

/-- The derivative of an entry of `χ` in the angle. -/
theorem shearEntry_turn (θ : Sphere) (e : planeAt θ) (i j : Fin 3) :
    angularD (fun ν => B.shearEntry F ν i j p) θ e =
      angularD (fun ν => (B.phase.jet p ν).chi) θ e ((0:ℝ),F.E i p) ((0:ℝ),F.E j p) := by
  let C : Form (ℝ × Space) →L[ℝ] ℝ := (ContinuousLinearMap.apply ℝ ℝ ((0:ℝ),F.E j p)).comp
    (ContinuousLinearMap.apply ℝ (Lin (ℝ × Space) ℝ) ((0:ℝ),F.E i p))
  have h1 : (fun ν => B.shearEntry F ν i j p) = fun ν => C (B.phase.jet p ν).chi := rfl
  have h2 := angularD_clm C (PhaseSlab.chi_smooth (P := B.phase) (θ := θ) hp) e
  rw [h1,h2]
  rfl

/-- `|d_ωχ[e]|` is the square sum of the derivatives of the nine entries. -/
theorem turn_size (θ : Sphere) (e : planeAt θ) :
    PhaseSlab.size B.slab p (two (angularD (fun ν => (B.phase.jet p ν).chi) θ e)) ^ 2 =
      ∑ i : Fin 3 × Fin 3, angularD (fun ν => B.shearEntry F ν i.1 i.2 p) θ e ^ 2 := by
  have h := PhaseSlab.chi_smooth (P := B.phase) (θ := θ) hp
  have h0 (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
      (C : Form (ℝ × Space) →L[ℝ] V) (hC : ∀ ν, C (B.phase.jet p ν).chi = 0) :
      C (angularD (fun ν => (B.phase.jet p ν).chi) θ e) = 0 := by
    rw [← angularD_clm C h e,show (fun ν => C (B.phase.jet p ν).chi) = fun _ => 0 from funext hC]
    exact angularD_of_line mdifferentiableAt_const (hasDerivAt_const _ _)
  rw [F.size_two_sq hp]
  · exact Finset.sum_congr rfl fun i _ =>
      congrArg (· ^ 2) (B.shearEntry_turn F hp θ e i.1 i.2).symm
  · exact h0 _ (ContinuousLinearMap.apply ℝ (Lin (ℝ × Space) ℝ) (B.slab.T p))
      fun ν => (chi_time (D := B.slab) hp B.phase ν).1
  · intro X
    exact h0 _ ((ContinuousLinearMap.apply ℝ ℝ (B.slab.T p)).comp
      (ContinuousLinearMap.apply ℝ (Lin (ℝ × Space) ℝ) X))
        fun ν => (chi_time (D := B.slab) hp B.phase ν).2 X

theorem nullArray_angle (θ : Sphere) : angleSize (B.nullArray F) θ p ≤ B.turnShear θ p := by
  refine (angleSize_le fun i => ?_).trans_eq (congrArg Real.sqrt ?_)
  · exact (((B.shearEntry_time F i.1 i.2 hp).comp
      (contMDiff_const.prodMk contMDiff_id)).of_le (by simp)) θ
  exact Finset.sum_congr rfl fun a _ => (B.turn_size F hp θ (planeBasis θ a)).symm

/-! ### The trace -/

include F in
/-- `τ_ω` is the trace of `χ_ω` in the frame of the slices. -/
theorem tau_entries (θ : Sphere) : tau B.phase p θ = ∑ i, B.shearEntry F θ i i p := by
  have hL := B.phase.laws (p := p) hp (mem_univ θ)
  refine AngularGeometry.trace_eq hL.invertible hL.symm (Q := spatial)
    (e := fun i => ((0:ℝ),F.E i p)) (fun X => ?_) fun X Y => ?_
  · have h1 (i : Fin 3) : (B.phase.jet p θ).g X ((0:ℝ),F.E i p) = B.slab.slice p X.2 (F.E i p) := by
      refine (PhaseSlab.metric_slice B.slab X _).trans ?_
      rw [mul_zero,zero_add]
    change ContinuousLinearMap.inr ℝ ℝ Space X.2 = _
    conv_lhs => rw [F.expand hp X.2,map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul,h1]
    rfl
  · have hn : B.slab.n p ≠ 0 := (B.slab.positive p.1 hp p.2).ne'
    have h1 : X = spatial X + (X.1 * B.slab.n p) • B.slab.T p := by
      refine Prod.ext ?_ ?_
      · change X.1 = 0 + (X.1 * B.slab.n p) * (B.slab.n p)⁻¹
        rw [zero_add,mul_assoc,mul_inv_cancel₀ hn,mul_one]
      · change X.2 = X.2 + (X.1 * B.slab.n p) • (0:Space)
        rw [smul_zero,add_zero]
    conv_rhs => rw [h1,map_add,map_smul,(chi_time (D := B.slab) hp B.phase θ).1,smul_zero,add_zero]

include F in
/-- `|τ_ω-τ_ν| ≤ √3|χ_ω-χ_ν|`. -/
theorem tau_increment_le (θ ν : Sphere) : |tau B.phase p θ - tau B.phase p ν| ≤
    √3 * PhaseSlab.size B.slab p (two ((B.phase.jet p θ).chi - (B.phase.jet p ν).chi)) := by
  rw [B.shear_size F θ ν hp,← Real.sqrt_mul (by norm_num),B.tau_entries F hp,B.tau_entries F hp,
    ← Finset.sum_sub_distrib]
  exact Real.abs_le_sqrt (trace_sq_le fun i =>
    B.shearEntry F θ i.1 i.2 p - B.shearEntry F ν i.1 i.2 p)

include F in
/-- `|d_ωτ| ≤ √3|d_ωχ|`. -/
theorem tau_turn_le (θ : Sphere) : ‖angularD (tau B.phase p) θ‖ ≤ √3 * B.turnShear θ p := by
  refine (opNorm_le_columns (planeBasis θ) _).trans ?_
  rw [turnShear,← Real.sqrt_mul (by norm_num),Finset.mul_sum]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun a _ => ?_)
  rw [Real.norm_eq_abs,sq_abs,B.turn_size F hp θ (planeBasis θ a)]
  let C : Form (ℝ × Space) →L[ℝ] ℝ := ∑ i, (ContinuousLinearMap.apply ℝ ℝ ((0:ℝ),F.E i p)).comp
    (ContinuousLinearMap.apply ℝ (Lin (ℝ × Space) ℝ) ((0:ℝ),F.E i p))
  have hC (A : Form (ℝ × Space)) : C A = ∑ i, A ((0:ℝ),F.E i p) ((0:ℝ),F.E i p) := by
    simp only [C,sum_apply]
    rfl
  have h1 : tau B.phase p = fun ν => C (B.phase.jet p ν).chi := funext fun ν => by
    rw [hC,B.tau_entries F hp ν]
    rfl
  have h2 : angularD (tau B.phase p) θ (planeBasis θ a) =
      ∑ i, angularD (fun ν => B.shearEntry F ν i i p) θ (planeBasis θ a) := by
    rw [h1,angularD_clm C (PhaseSlab.chi_smooth (P := B.phase) (θ := θ) hp) (planeBasis θ a),hC]
    exact Finset.sum_congr rfl fun i _ => (B.shearEntry_turn F hp θ (planeBasis θ a) i i).symm
  rw [h2]
  exact trace_sq_le fun i => angularD (fun ν => B.shearEntry F ν i.1 i.2 p) θ (planeBasis θ a)

include F in
theorem tauArray_angle (θ : Sphere) : angleSize B.tauArray θ p ≤ √3 * B.turnShear θ p := by
  refine le_trans ?_ (B.tau_turn_le F hp θ)
  have h1 : ContMDiffAt (𝓡 2) 𝓘(ℝ,ℝ) ∞ (tau B.phase p) θ :=
    PhaseSlab.joint_angle (PhaseSlab.joint_tau B.phase) hp (mem_univ θ)
  refine ContinuousLinearMap.opNorm_le_bound _ (ContinuousLinearMap.opNorm_nonneg _) fun e => ?_
  let L : ℝ →L[ℝ] EuclideanSpace ℝ Unit :=
    (EuclideanSpace.equiv Unit ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ ℝ)
  have h2 : angularD (B.tauArray p) θ e = L (angularD (tau B.phase p) θ e) := angularD_clm L h1 e
  have h3 (x : ℝ) : ‖L x‖ = |x| := by
    rw [EuclideanSpace.norm_eq,Fintype.sum_unique,Real.sqrt_sq (norm_nonneg _)]
    rfl
  rw [h2,h3]
  exact (angularD (tau B.phase p) θ).le_opNorm e

end BufferSlab
end Curvature.Optical.Buffer
