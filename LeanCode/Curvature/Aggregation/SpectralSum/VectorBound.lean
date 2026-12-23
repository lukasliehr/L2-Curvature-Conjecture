import Curvature.Aggregation.SpectralSum.EnergyBound
import Curvature.Aggregation.SpectralSum.Multipliers

/-!
# One scalar and one vector

For Lemma `st:fd147-1:tensor-annuli`, step 3. For a fixed multiplier `m` and a constant `Q` suppose
`‖A_qg‖₀ ≤ Q e_p‖g‖` on all shells and for all `p`, where `q = m a_p`. Put `W = A_{bq}(λ⁻¹h)` and
`G = A_{qN}h`. Then `∇W + iG`, `ΛW` and `Λ⁻¹div G` are bounded by `C e_p‖h‖`, and integration by
parts gives `‖G‖₀ ≤ (20πC + 4Q) e_p‖h‖` for every component of `G`.
-/

open Filter MeasureTheory Set
open scoped ComplexConjugate ContDiff ENNReal Topology
noncomputable section
set_option synthInstance.maxSize 3072

namespace Curvature.Aggregation

open Angular (Space Sphere)
open Spectral hiding annulus
open SpectralSum
open Strichartz (inversePower radialPower)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Initial.Annulus.Parameters A}

/-- Two bounds with a real factor in succession. -/
theorem SpectralSum.ofReal_chain {a b N : ℝ} {P : ℝ≥0∞} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : P ≤ ENNReal.ofReal b * ENNReal.ofReal N) :
    ENNReal.ofReal a * P ≤ ENNReal.ofReal (a * (b * N)) := by
  rw [ENNReal.ofReal_mul ha,ENNReal.ofReal_mul hb]
  exact mul_le_mul' le_rfl h

namespace SignedPrefix

variable {C : PrefixChoices p} {S η : ℝ} (X : SignedPrefix C S η)
    {z : ℝ × Space → Sphere → ℝ} {G δ B : ℝ} {h : Space → ℂ}

theorem out_aesm (hδ : 0 < δ) (hz : SmoothAmp S z) (d : Datum (band δ B) h) :
    AEStronglyMeasurable (X.out z h) X.dV₀ :=
  (X.slab_aesm (X.out_regular hδ hz d).1.continuousOn).1

variable {X} in
theorem Own.out_memLp (hz : X.Own z G) (hδ : 0 < δ) (d : Datum (band δ B) h) :
    MemLp (X.out z h) 2 X.dV₀ :=
  ⟨X.out_aesm hδ hz.smooth d,(hz.out_band hδ d).1.trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top d.square.2)⟩

/-- The components of a vector output are regular. -/
theorem vectorOut_regular (hδ : 0 < δ) (hz : SmoothAmp S z) (d : Datum (band δ B) h) (i : Fin 3) :
    SpaceC1 S fun x => X.vectorOut z h x i :=
  (X.out_regular hδ (hz.mul (X.normal_component i)) d).1.congr fun _ hx =>
    X.vectorOut_apply hz hx (d.integrable (band_support hδ)) i

end SignedPrefix

namespace PhysicalData

variable {C : PhysicalChoices p} {S η : ℝ} (D : PhysicalData C S η) (hη : η ≤ C.tests.ηsym)
include hη

/-- The symbols have finite own norm. -/
theorem shellSymbol_own (o : Option (Fin 3)) (m : ℕ) :
    D.Own (D.shellSymbol o m) (C.tests.phys * η) := by
  refine .of_le (D.shellSymbol_smooth o m) D.phys_size.1
    ((le_add_self.trans le_self_add).trans (D.bounds hη).wave_le) fun x hx θ => ?_
  have h1 : |D.b x θ - 1| ^ m ≤ 1 :=
    pow_le_one₀ (abs_nonneg _) ((D.lapse_near hx θ).1.trans (by norm_num))
  have h2 := D.mult_le hx θ o
  have h3 : |C.χ₀ x.2| ≤ 1 := by
    have := C.range x.2
    exact abs_le.mpr ⟨by linarith [this.1],this.2⟩
  change |D.mult o x θ * (C.χ₀ x.2 * D.wave x θ * (D.b x θ - 1) ^ m)| ≤ |D.wave x θ|
  rw [abs_mul,abs_mul,abs_mul,abs_pow]
  calc |D.mult o x θ| * (|C.χ₀ x.2| * |D.wave x θ| * |D.b x θ - 1| ^ m) ≤
      1 * (1 * |D.wave x θ| * 1) := by gcongr
    _ = _ := by ring

/-- **Step 3.** A scalar bound for all powers and shells gives the vector bound. -/
theorem vector_step (o : Option (Fin 3)) {Q : ℝ} (hQ : 0 ≤ Q)
    (h0 : ∀ (m j : ℕ) (h : Space → ℂ), Datum (octave j) h →
      eLpNorm (D.out (D.shellSymbol o m) h) 2 D.dV₀ ≤
        ENNReal.ofReal (Q * D.e m) * eLpNorm h 2 volume)
    {m j : ℕ} {h : Space → ℂ} (d : Datum (octave j) h) (k : Fin 3) :
    eLpNorm (D.out (fun x θ => D.shellSymbol o m x θ *
      D.datum.slab.slice x (D.N x θ) (D.frame.E k x)) h) 2 D.dV₀ ≤
        ENNReal.ofReal ((20 * Real.pi * C.shellConstant + 4 * Q) * D.e m) *
          eLpNorm h 2 volume := by
  have hδ : (0:ℝ) < 2^j := by positivity
  have d' := d.mono (octave_band j)
  have hh := d'.integrable (band_support hδ)
  obtain ⟨⟨di,ni⟩,dr,nr⟩ := octave_shift d
  have di' := di.mono (octave_band j)
  have dr' := dr.mono (octave_band j)
  have hh' := di'.integrable (band_support hδ)
  set q := D.shellSymbol o m with hq'
  obtain ⟨-,sb,-,oq,-⟩ := D.shell_symbols hη o m
  have hq : SmoothAmp S q := D.shellSymbol_smooth o m
  have hs (g : Space → ℂ) (dg : Datum (octave j) g) :
      eLpNorm (D.out (fun x θ => D.b x θ * q x θ) g) 2 D.dV₀ ≤
          ENNReal.ofReal (2 * Q * D.e m) * eLpNorm g 2 volume ∧
        eLpNorm (D.out (fun x θ => (D.b x θ)⁻¹ * q x θ) g) 2 D.dV₀ ≤
          ENNReal.ofReal (2 * Q * D.e m) * eLpNorm g 2 volume := by
    have h1 := D.lapse_shift hδ (dg.mono (octave_band j)) (D.shellSymbol_own hη o 0) hQ
      (fun m => by
        simp only [← D.shellSymbol_power]
        exact h0 m j g dg) m
    simp only [← D.shellSymbol_power] at h1
    exact h1
  have hA : 0 ≤ C.shellConstant := zero_le_one.trans C.one_le_shellConstant
  have hN : eLpNorm h 2 volume = ENNReal.ofReal (eLpNorm h 2 volume).toReal :=
    (ENNReal.ofReal_toReal d.square.2.ne).symm
  set N := (eLpNorm h 2 volume).toReal with hN'
  have hN0 : 0 ≤ N := ENNReal.toReal_nonneg
  have he := (D.e_pos m).le
  have hπ := Real.pi_pos.le
  -- the four functions
  let W := D.out (fun x θ => D.b x θ * q x θ) (inversePower 1 h)
  let dd := complexDiv D.datum.slab (D.vectorOut q h)
  let R : Fin 3 → ℝ × Space → ℂ := fun k => D.out (fun x θ =>
    spaceD (fun y => D.b y θ * q y θ) x (D.frame.E k x)) (inversePower 1 h)
  let G : Fin 3 → ℝ × Space → ℂ := fun k => D.out (fun x θ => q x θ *
    D.datum.slab.slice x (D.N x θ) (D.frame.E k x)) h
  have hd : dd =ᵐ[D.dV₀] fun x => D.out (D.divN q) h x -
      Complex.I * D.out (fun x θ => (D.b x θ)⁻¹ * q x θ) (radialPower 1 h) x :=
    D.flat_mem.mono fun x hx => D.vectorOut_div hδ hq d' hx
  have hib : SmoothAmp S fun x θ => (D.b x θ)⁻¹ * q x θ :=
    (D.lapse_smooth.inv fun x hx θ => (D.lapse_pos hx θ).ne').mul hq
  -- the bounds
  have bW : eLpNorm W 2 D.dV₀ ≤ ENNReal.ofReal (2 * Q * D.e m * ((2^j)⁻¹ * N)) := by
    exact (hs _ di).1.trans (ofReal_chain (by positivity) (by positivity) (hN ▸ ni))
  have bR (k : Fin 3) : eLpNorm (R k) 2 D.dV₀ ≤
      ENNReal.ofReal (4 * Real.pi * (C.shellConstant * D.e m) * N) := by
    refine ((sb.own k).out_band hδ d').2.trans_eq ?_
    rw [ENNReal.ofReal_mul (q := N) (by positivity),← hN]
  have bd : eLpNorm dd 2 D.dV₀ ≤ ENNReal.ofReal (4 * Real.pi * (C.shellConstant * D.e m) *
      (2*2^j) * N + 2 * Q * D.e m * (2*2^j * N)) := by
    rw [eLpNorm_congr_ae hd,ENNReal.ofReal_add (by positivity) (by positivity)]
    refine (eLpNorm_sub_le (D.out_aesm hδ oq.smooth d')
      ((D.out_aesm hδ hib dr').const_mul _) one_le_two).trans (add_le_add ?_ ?_)
    · refine (oq.out_band hδ d').1.trans_eq ?_
      rw [ENNReal.ofReal_mul (q := N) (by positivity),← hN]
    · have h2 : eLpNorm (fun x => Complex.I * D.out (fun x θ => (D.b x θ)⁻¹ * q x θ)
          (radialPower 1 h) x) 2 D.dV₀ =
            eLpNorm (D.out (fun x θ => (D.b x θ)⁻¹ * q x θ) (radialPower 1 h)) 2 D.dV₀ :=
        eLpNorm_congr_norm_ae (.of_forall fun x => by rw [norm_mul,Complex.norm_I,one_mul])
      rw [h2]
      exact (hs _ dr).2.trans (ofReal_chain (by positivity) (by positivity) (hN ▸ nr))
  -- the functions are square integrable
  have mW : MemLp W 2 D.dV₀ :=
    ⟨D.out_aesm hδ sb.smooth di',bW.trans_lt ENNReal.ofReal_lt_top⟩
  have mR (k : Fin 3) : MemLp (R k) 2 D.dV₀ :=
    ⟨D.out_aesm hδ (sb.own k).smooth di',(bR k).trans_lt ENNReal.ofReal_lt_top⟩
  have md : MemLp dd 2 D.dV₀ := by
    refine ⟨AEStronglyMeasurable.congr ?_ hd.symm,bd.trans_lt ENNReal.ofReal_lt_top⟩
    exact (D.out_aesm hδ oq.smooth d').sub ((D.out_aesm hδ hib dr').const_mul _)
  have mG (k : Fin 3) : MemLp (G k) 2 D.dV₀ := by
    have h1 := (D.shellSymbol_own hη o m).mul (D.component_smooth D.frame k) zero_le_one
      fun x hx θ => D.component_le D.frame hx θ k
    exact (h1.congr fun x _ θ => mul_comm _ _).out_memLp hδ d'
  -- integration by parts
  have hparts : ∫ x, (W x * conj (dd x) +
      ∑ k, (R k x - Complex.I * G k x) * conj (G k x)) ∂D.dV₀ = 0 := by
    refine Eq.trans (integral_congr_ae (D.flat_mem.mono fun x hx => ?_))
      (D.frame_parts (R := 2 * C.R) D.frame (f := W) (J := D.vectorOut q h) (g := G)
        (D.out_regular hδ sb.smooth di').1 (D.vectorOut_regular hδ hq d') (fun x _ hR => ?_)
          fun x hx i => D.vectorOut_expand D.frame hq hx hh i)
    · refine congrArg (fun t => W x * conj (dd x) + t) (Finset.sum_congr rfl fun k _ => ?_)
      refine congrArg (· * conj (G k x)) ?_
      refine Eq.symm (((D.out_regular hδ sb.smooth di').2 x hx (D.frame.E k x)).trans ?_)
      rw [radial_inverse hδ d']
      refine congrArg (fun t => R k x - Complex.I * t) (D.out_amplitude (fun θ => ?_) h)
      have h2 := inv_mul_cancel₀ (D.lapse_pos hx θ).ne'
      change (D.b x θ)⁻¹ * D.datum.slab.slice x (D.N x θ) (D.frame.E k x) *
        (D.b x θ * q x θ) = q x θ * D.datum.slab.slice x (D.N x θ) (D.frame.E k x)
      linear_combination q x θ * D.datum.slab.slice x (D.N x θ) (D.frame.E k x) * h2
    · exact D.out_off (fun θ => by rw [hq',D.shellSymbol_off o m hR.le,mul_zero]) _
  have hr : 0 ≤ 4 * Real.pi * (C.shellConstant * D.e m) * N := by positivity
  have hs' : 0 ≤ (8 * Real.pi * C.shellConstant + 4 * Q) * D.e m * N := by positivity
  refine (energy_bound mW md mR mG hparts hr hs' bR ?_ k).trans_eq ?_
  · refine (mul_le_mul' bW bd).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : 2 * Q * D.e m * ((2^j)⁻¹ * N) * (4 * Real.pi * (C.shellConstant * D.e m) *
        (2*2^j) * N + 2 * Q * D.e m * (2*2^j * N)) =
          (2 * Q) * (8 * Real.pi * C.shellConstant + 4 * Q) * (D.e m * N) ^ 2 := by
      field_simp
      ring
    rw [h1,mul_assoc _ (D.e m),mul_pow _ (D.e m * N),sq (8 * Real.pi * C.shellConstant + 4 * Q)]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
      (sq_nonneg _)
    have h2 : 0 ≤ 8 * Real.pi * C.shellConstant := by positivity
    linarith
  · rw [hN,← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring

end PhysicalData

end Curvature.Aggregation
