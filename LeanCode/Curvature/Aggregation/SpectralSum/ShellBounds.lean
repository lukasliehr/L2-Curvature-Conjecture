import Curvature.Aggregation.SpectralSum.CartesianSlope
import Curvature.Aggregation.SpectralSum.ScalarAnnulus
import Curvature.Aggregation.SpectralSum.VectorBound

/-!
# The bounds on one shell

For Lemma `st:fd147-1:tensor-annuli`, end of step 3. The scalar annulus lemma is the premise of the
vector step for `m = 1`. The components of the resulting vector bound are the scalar premise for
`m = g_t(N,E_k)`, which gives the vector bound in all cases. The lapse assertion then bounds
`A_{bqN}` and `A_{b⁻¹qN}`, and with `∇(ρY) = A_{∇(ρq)}h - iρA_{b⁻¹qN}(λh)` the Cartesian derivative
of `ρY` in `L²(dt dx)`.
-/

open Filter MeasureTheory Set
open scoped ComplexConjugate ContDiff ENNReal Topology
noncomputable section
set_option synthInstance.maxSize 3072

namespace Curvature.Aggregation

open Angular (Space Sphere)
open Optical.Buffer (SliceFrame)
open Spectral hiding annulus
open SpectralSum
open Strichartz (inversePower radialPower)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Initial.Annulus.Parameters A}

namespace SignedPrefix

variable {C : PrefixChoices p} {S η : ℝ} (X : SignedPrefix C S η) {x : ℝ × Space}

/-- `‖f‖_{L²(dt dx)} ≤ K‖f‖_{L²(dV₀)}`. -/
theorem slab_norm_le (f : ℝ × Space → ℝ) :
    eLpNorm f 2 (slabMeasure S) ≤ ENNReal.ofReal C.K * eLpNorm f 2 X.dV₀ := by
  have hK : 0 < C.K := zero_lt_one.trans_le C.one_le_K
  have h1 : slabMeasure S ≤ ENNReal.ofReal (C.K ^ 2) • X.dV₀ := by
    rw [slabMeasure,← closedSlab_prod,X.flat_density,← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
    conv_lhs => rw [← withDensity_one (μ := (volume : Measure (ℝ × Space)).restrict (closedSlab S))]
    refine withDensity_mono ((ae_restrict_mem (slab_measurable S)).mono fun x hx => ?_)
    change 1 ≤ ENNReal.ofReal (C.K ^ 2) * ENNReal.ofReal (X.rho x)
    rw [← ENNReal.ofReal_mul (sq_nonneg _),ENNReal.one_le_ofReal]
    exact (inv_le_iff_one_le_mul₀' (pow_pos hK 2)).mp (X.rho_bounds hx.1).1
  refine (eLpNorm_mono_measure f h1).trans_eq ?_
  rw [norm_smul_two X.dV₀ f (pow_pos hK 2),Real.sqrt_sq hK.le]

/-- The Cartesian derivative is controlled by the derivatives along an adapted frame. -/
theorem cartSlope_frame (F : SliceFrame X.datum.slab) (hx : x.1 ∈ Icc 0 S) (f : ℝ × Space → ℂ) :
    cartSlope f x ≤ 3 * C.K * ∑ k, ‖spaceD f x (F.E k x)‖ := by
  have hK := C.one_le_K
  have hK0 : 0 < C.K := zero_lt_one.trans_le hK
  have h1 (i k : Fin 3) : |X.datum.slab.slice x (unitVec i) (F.E k x)| ≤ C.K := by
    refine (Optical.Buffer.slice_abs_le (D := X.datum.slab) hx _ _).trans ?_
    have h2 : X.datum.slab.length x (F.E k x) = 1 := by
      change √(X.datum.slab.slice x (F.E k x) (F.E k x)) = 1
      rw [F.ortho x hx k k,if_pos rfl,Real.sqrt_one]
    rw [h2,mul_one]
    refine Real.sqrt_le_iff.mpr ⟨hK0.le,((X.compared x hx (unitVec i)).2).trans ?_⟩
    rw [show ‖unitVec i‖ = 1 by simp,one_pow,mul_one]
    exact le_self_pow₀ hK two_ne_zero
  have h3 (i : Fin 3) : ‖spaceD f x (unitVec i)‖ ≤ C.K * ∑ k, ‖spaceD f x (F.E k x)‖ := by
    conv_lhs => rw [F.expand hx (unitVec i)]
    rw [map_sum,Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [map_smul,norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (h1 i k) (norm_nonneg _)
  have h0 : 0 ≤ C.K * ∑ k, ‖spaceD f x (F.E k x)‖ :=
    mul_nonneg hK0.le (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  refine Real.sqrt_le_iff.mpr ⟨by linarith,?_⟩
  refine (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h3 i) 2).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  nlinarith [sq_nonneg (C.K * ∑ k, ‖spaceD f x (F.E k x)‖)]

end SignedPrefix

namespace PhysicalChoices

variable (C : PhysicalChoices p) (CTP : ℝ)

/-- The scalar constant for all multipliers. -/
def scalarShell : ℝ := 20 * Real.pi * C.shellConstant + 4 * C.scalarConstant CTP

/-- The vector constant for all multipliers. -/
def vectorShell : ℝ := 20 * Real.pi * C.shellConstant + 4 * C.scalarShell CTP

/-- The constant for the Cartesian derivative. -/
def slopeShell : ℝ :=
  9 * C.K ^ 2 * (8 * Real.pi * C.shellConstant + 4 * C.K ^ 2 * C.vectorShell CTP)

theorem shell_nonneg : 0 ≤ C.scalarConstant CTP ∧ 0 ≤ C.scalarShell CTP ∧ 0 ≤ C.vectorShell CTP ∧
    0 ≤ C.slopeShell CTP := by
  have h1 : 0 ≤ C.scalarConstant CTP := zero_le_one.trans (le_max_left _ _)
  have h2 := zero_le_one.trans C.one_le_shellConstant
  have h3 := Real.pi_pos.le
  have h4 : 0 ≤ C.scalarShell CTP := by
    rw [scalarShell]
    positivity
  have h5 : 0 ≤ C.vectorShell CTP := by
    rw [vectorShell]
    positivity
  refine ⟨h1,h4,h5,?_⟩
  rw [slopeShell]
  positivity

end PhysicalChoices

namespace PhysicalData

variable {C : PhysicalChoices p} {S η : ℝ} (D : PhysicalData C S η) (hη : η ≤ C.tests.ηsym)
    {CTP : ℝ} (T : D.SignedTest CTP) {m j : ℕ} {h : Space → ℂ}

/-- The components of the vector amplitude `qN`. -/
def shellComponent (o : Option (Fin 3)) (m : ℕ) (k : Fin 3) (x : ℝ × Space) (θ : Sphere) : ℝ :=
  D.shellSymbol o m x θ * D.datum.slab.slice x (D.N x θ) (D.frame.E k x)

include hη in
theorem shellComponent_own (o : Option (Fin 3)) (m : ℕ) (k : Fin 3) :
    D.Own (D.shellComponent o m k) (C.tests.phys * η) :=
  (((D.shellSymbol_own hη o m).mul (D.component_smooth D.frame k) zero_le_one
    fun _ hx θ => D.component_le D.frame hx θ k).congr fun _ _ _ => mul_comm _ _).mono
      (one_mul _).le

include hη T

/-- The scalar bound for every multiplier. -/
theorem scalar_shell (o : Option (Fin 3)) (d : Datum (octave j) h) :
    eLpNorm (D.out (D.shellSymbol o m) h) 2 D.dV₀ ≤
      ENNReal.ofReal (C.scalarShell CTP * D.e m) * eLpNorm h 2 volume := by
  obtain ⟨hQ,-⟩ := C.shell_nonneg CTP
  have hA := zero_le_one.trans C.one_le_shellConstant
  have hπ := Real.pi_pos.le
  have h0 (m j : ℕ) (h : Space → ℂ) (d : Datum (octave j) h) :
      eLpNorm (D.out (D.shellSymbol none m) h) 2 D.dV₀ ≤
        ENNReal.ofReal (C.scalarConstant CTP * D.e m) * eLpNorm h 2 volume := by
    refine le_trans (le_of_eq ?_) (scalar_data hη T (d.mono (octave_annulus j)))
    refine congrArg (fun f => eLpNorm f 2 D.dV₀) (funext fun x => ?_)
    exact D.out_amplitude (w := D.aSymbol m) (fun θ => one_mul _) h
  cases o with
  | none =>
    refine (h0 m j h d).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right ?_ (D.e_pos m).le)) le_rfl)
    rw [PhysicalChoices.scalarShell]
    have h1 : 0 ≤ 20 * Real.pi * C.shellConstant := by positivity
    linarith
  | some k =>
    refine le_trans (le_of_eq ?_) (D.vector_step hη none hQ h0 d k)
    refine congrArg (fun f => eLpNorm f 2 D.dV₀) (funext fun x => ?_)
    refine D.out_amplitude (fun θ => ?_) h
    change D.datum.slab.slice x (D.N x θ) (D.frame.E k x) * D.aSymbol m x θ =
      1 * D.aSymbol m x θ * D.datum.slab.slice x (D.N x θ) (D.frame.E k x)
    ring

/-- The vector bound for every multiplier. -/
theorem vector_shell (o : Option (Fin 3)) (d : Datum (octave j) h) (k : Fin 3) :
    eLpNorm (D.out (D.shellComponent o m k) h) 2 D.dV₀ ≤
      ENNReal.ofReal (C.vectorShell CTP * D.e m) * eLpNorm h 2 volume :=
  D.vector_step hη o (C.shell_nonneg CTP).2.1 (fun _ _ _ d => D.scalar_shell hη T o d) d k

/-- The vector bounds with a factor `b` or `b⁻¹`. -/
theorem lapse_shell (o : Option (Fin 3)) (d : Datum (octave j) h) (k : Fin 3) :
    eLpNorm (D.out (fun x θ => D.b x θ * D.shellComponent o m k x θ) h) 2 D.dV₀ ≤
        ENNReal.ofReal (2 * C.vectorShell CTP * D.e m) * eLpNorm h 2 volume ∧
      eLpNorm (D.out (fun x θ => (D.b x θ)⁻¹ * D.shellComponent o m k x θ) h) 2 D.dV₀ ≤
        ENNReal.ofReal (2 * C.vectorShell CTP * D.e m) * eLpNorm h 2 volume := by
  have hP (m : ℕ) (x : ℝ × Space) (θ : Sphere) : D.shellComponent o m k x θ =
      (D.b x θ - 1) ^ m * D.shellComponent o 0 k x θ := by
    rw [shellComponent,D.shellSymbol_power o m,shellComponent,mul_assoc]
  have hδ : (0:ℝ) < 2^j := by positivity
  have h1 := D.lapse_shift hδ (d.mono (octave_band j)) (D.shellComponent_own hη o 0 k)
    (C.shell_nonneg CTP).2.2.1 (fun m => by
      simp only [← hP]
      exact D.vector_shell hη T o d k) m
  simp only [← hP] at h1
  exact h1

/-- The length of `A_{bqN}h` on a shell. -/
theorem length_shell (o : Option (Fin 3)) (d : Datum (octave j) h) :
    eLpNorm (fun x => vecLength D.datum.slab x
      (D.vectorOut (fun x θ => D.b x θ * D.shellSymbol o m x θ) h x)) 2 D.dV₀ ≤
        ENNReal.ofReal (6 * C.vectorShell CTP * D.e m) * eLpNorm h 2 volume := by
  have hδ : (0:ℝ) < 2^j := by positivity
  have d' := d.mono (octave_band j)
  have hq : SmoothAmp S fun x θ => D.b x θ * D.shellSymbol o m x θ :=
    D.lapse_smooth.mul (D.shellSymbol_smooth o m)
  let g : Fin 3 → ℝ × Space → ℂ := fun k =>
    D.out (fun x θ => D.b x θ * D.shellComponent o m k x θ) h
  have hg (k : Fin 3) : AEStronglyMeasurable (g k) D.dV₀ :=
    D.out_aesm hδ (D.lapse_smooth.mul (D.shellComponent_own hη o m k).smooth) d'
  have h1 : eLpNorm (fun x => vecLength D.datum.slab x
      (D.vectorOut (fun x θ => D.b x θ * D.shellSymbol o m x θ) h x)) 2 D.dV₀ ≤
        eLpNorm (∑ k, fun x => ‖g k x‖) 2 D.dV₀ := by
    refine eLpNorm_mono_ae (D.flat_mem.mono fun x hx => ?_)
    have h2 := D.vectorOut_frame D.frame hq hx (d'.integrable (band_support hδ))
    have h3 (k : Fin 3) : D.out (fun x θ => D.b x θ * D.shellSymbol o m x θ *
        D.datum.slab.slice x (D.N x θ) (D.frame.E k x)) h x = g k x :=
      D.out_amplitude (fun θ => mul_assoc _ _ _) h
    simp only [h3] at h2
    have h4 : 0 ≤ ∑ k, ‖g k x‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    rw [Real.norm_of_nonneg (vecLength_nonneg _ _),Finset.sum_apply,Real.norm_of_nonneg h4]
    refine le_of_sq_le_sq (h2.trans_le ?_) h4
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun k _ => norm_nonneg _
  refine h1.trans ((eLpNorm_sum_le (fun k _ => (hg k).norm) one_le_two).trans ?_)
  refine (Finset.sum_le_sum fun k _ => (eLpNorm_norm (g k)).trans_le
    (D.lapse_shell hη T o d k).1).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc]
  congr 1
  rw [show ((3:ℕ):ℝ≥0∞) = ENNReal.ofReal 3 by norm_num,← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  ring

end PhysicalData

end Curvature.Aggregation
