import Curvature.Aggregation.SpectralSum.CellSum
import Curvature.Aggregation.SpectralSum.Lattice
import Curvature.Aggregation.SpectralSum.SignedTest

/-!
# The scalar annulus from signed cap sums

Lemma `st:fd147-1:scalar-annulus`. For the constant
`C_s = max(1, √(2K₀((1 + C_L r_*²)C_phys² + C_TP)))`, chosen before the slab and the datum, one has
`‖U_{m,0}h‖_{L²(dV₀)} ≤ C_s e_m ‖h‖` for every datum with `η ≤ η_sym` which satisfies the signed cap
hypothesis, all `m, j ≥ 0` and every `h ∈ L²(𝒜_Λ)`, `Λ = 2^j`. The datum is divided into the cells
of the macrocaps. On a cell the field is the sum of the cap fields `V_ν`, `ν ∈ Γ(Ω)`. Their squares
are controlled by field (2), and their cross terms by the lattice count for neighbouring centres and
by the signed hypothesis for separated ones.
-/

open Filter MeasureTheory Set
open scoped ComplexConjugate ENNReal Topology
noncomputable section
set_option synthInstance.maxSize 3072

namespace Curvature.Aggregation

open Angular (Space Sphere)
open Initial.Differentiate (unit)
open Spectral

namespace CapSystem

variable {κ : CapConstants} {j : ℕ} (K : CapSystem κ j) {h : Space → ℂ}

/-! ### The partition of a datum -/

/-- The restriction of a datum to the cell of a macrocap. -/
def restrict (k : Fin κ.K₀) (h : Space → ℂ) : Space → ℂ := (K.cell (K.Ω k)).indicator h

theorem restrict_datum (d : Datum (annulus (2^j)) h) (k : Fin κ.K₀) :
    Datum (K.cell (K.Ω k)) (K.restrict k h) :=
  ⟨d.borel.indicator (K.cell_measurable k),fun _ hξ => indicator_of_notMem hξ h,
    d.square.indicator (K.cell_measurable k)⟩

/-- Every function of the values with `F(0) = 0` is the sum over the restrictions, since the
macrocaps are a partition of the sphere. -/
theorem restrict_apply_sum {M : Type*} [AddCommMonoid M] {F : ℂ → M} (hF : F 0 = 0)
    (d : Datum (annulus (2^j)) h) (ξ : Space) : ∑ k, F (K.restrict k h ξ) = F (h ξ) := by
  by_cases hξ : ξ ∈ annulus (2^j)
  · obtain ⟨k,hk,hu⟩ := (K.macrocaps (unit ξ)).1
    rw [Finset.sum_eq_single k]
    · rw [restrict,indicator_of_mem (show ξ ∈ K.cell (K.Ω k) from ⟨hξ,hk⟩)]
    · intro k' _ hne
      rw [restrict,indicator_of_notMem fun h1 => hne (hu k' h1.2),hF]
    · exact fun h1 => absurd (Finset.mem_univ k) h1
  · rw [d.off ξ hξ,hF]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [restrict,indicator_of_notMem fun h1 => hξ h1.1,hF]

/-- The squares of the norms of the restrictions add up. -/
theorem restrict_norm (d : Datum (annulus (2^j)) h) :
    ∑ k, eLpNorm (K.restrict k h) 2 volume ^ 2 = eLpNorm h 2 volume ^ 2 := by
  simp only [Initial.RadialPlancherel.square]
  rw [← lintegral_finsetSum _ fun k _ => (K.restrict_datum d k).borel.enorm.pow_const 2]
  refine lintegral_congr fun ξ => ?_
  exact K.restrict_apply_sum (F := fun z => ‖z‖ₑ ^ 2) (by simp) d ξ

/-- On the cell of `Ω` the weights with centres in `Γ(Ω)` sum to one. -/
theorem centres_sum {k : Fin κ.K₀} (d : Datum (K.cell (K.Ω k)) h) (ξ : Space) :
    ∑ ν ∈ K.centres (K.Ω k), angularMul (K.η ν) h ξ = h ξ := by
  by_cases hξ : ξ ∈ K.cell (K.Ω k)
  · have h1 : ∑ ν ∈ K.centres (K.Ω k), K.η ν (unit ξ) = 1 := by
      rw [← K.sum (unit ξ)]
      refine Finset.sum_subset (fun ν hν => (K.mem_centres.mp hν).1) fun ν hν h2 => ?_
      exact K.η_off hν fun h3 => h2 (K.mem_centres.mpr ⟨hν,unit ξ,h3,hξ.2⟩)
    simp only [angularMul]
    rw [← Finset.sum_mul,← Complex.ofReal_sum,h1,Complex.ofReal_one,one_mul]
  · simp only [angularMul,d.off ξ hξ,mul_zero,Finset.sum_const_zero]

/-- The masses on a cell: `∑_{ν ∈ Γ(Ω)} γ_ν² ≤ ‖h‖²`. -/
theorem centres_mass (Ω : Set Sphere) (d : Datum (annulus (2^j)) h) :
    ∑ ν ∈ K.centres Ω, K.γ h ν ^ 2 ≤ (eLpNorm h 2 volume).toReal ^ 2 := by
  refine (Finset.sum_le_sum_of_subset_of_nonneg (fun ν hν => (K.mem_centres.mp hν).1)
    fun ν _ _ => sq_nonneg _).trans_eq ?_
  rw [← ENNReal.toReal_pow,← K.γ_sum d,
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun ν _ => sq_nonneg _)]

open Classical in
/-- The two-element subsets of `Γ(Ω)` which are not separated. Every centre lies in at most
`C_L r_*²` of them. -/
def neighbourPairs (Ω : Set Sphere) : Finset (Sym2 Sphere) :=
  ((K.centres Ω).sym2.filter fun z => ¬z.IsDiag) \ K.separatedPairs Ω

open Classical in
theorem neighbour_card (Ω : Set Sphere) (ν : Sphere) :
    (((K.neighbourPairs Ω).filter fun z => ν ∈ z).card : ℝ) ≤ κ.lattice * κ.r ^ 2 := by
  refine le_trans ?_ ((K.lattice ν).2 κ.r κ.one_le_r)
  refine Nat.cast_le.mpr ((Finset.card_le_card (t := (K.Γ.filter fun ν' : Sphere =>
    K.r ν ν' ≤ κ.r).image fun ν' => s(ν,ν')) fun z hz => ?_).trans Finset.card_image_le)
  obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hz
  obtain ⟨h3,h4⟩ := Finset.mem_sdiff.mp h1
  obtain ⟨ν',rfl⟩ := Sym2.mem_iff_exists.mp h2
  obtain ⟨h5,h6⟩ := Finset.mem_filter.mp h3
  obtain ⟨h7,h8⟩ := Finset.mk_mem_sym2_iff.mp h5
  refine Finset.mem_image.mpr ⟨ν',Finset.mem_filter.mpr ⟨(K.mem_centres.mp h8).1,?_⟩,rfl⟩
  by_contra! h9
  exact h4 (mem_separatedPairs.mpr ⟨h7,h8,fun h => h6 (Sym2.mk_isDiag_iff.mpr h),h9.le⟩)

end CapSystem

namespace SignedPrefix

variable {c : Extension.Classical.Choices} {B : Extension.Classical.Setup c}
    {p : Initial.Annulus.Parameters B} {C : PrefixChoices p} {S η : ℝ} (X : SignedPrefix C S η)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {q : ℝ × Space → Sphere → V}
    {x : ℝ × Space}

/-- A finite sum of data passes under the integral. -/
theorem synth_sum {I : Type*} (s : Finset I) (hx : x.1 ∈ Icc 0 S) (hq : Continuous (q x))
    {h : I → Space → ℂ} (hh : ∀ i ∈ s, Integrable (h i)) {g : Space → ℂ}
    (hg : ∀ ξ, ∑ i ∈ s, h i ξ = g ξ) : ∑ i ∈ s, X.synth q (h i) x = X.synth q g x := by
  refine (integral_finsetSum s fun i hi => X.synth_integrable hx hq (hh i hi)).symm.trans ?_
  refine integral_congr_ae (.of_forall fun ξ => ?_)
  by_cases hξ : ξ = 0
  · simp only [hξ,integrand_origin,Finset.sum_const_zero]
  · simp only [integrand_apply _ _ _ hξ]
    rw [← Finset.sum_smul,← Finset.mul_sum,hg]

end SignedPrefix

namespace PhysicalData

variable {c : Extension.Classical.Choices} {B : Extension.Classical.Setup c}
    {p : Initial.Annulus.Parameters B} {C : PhysicalChoices p} {S η : ℝ} {D : PhysicalData C S η}

/-- The constant `(1 + C_L r_*²) C_phys² + C_TP` of one cell. -/
def _root_.Curvature.Aggregation.PhysicalChoices.cellConstant (C : PhysicalChoices p) (CTP : ℝ) :
    ℝ := (1 + C.caps.lattice * C.caps.r ^ 2) * C.tests.phys ^ 2 + CTP

/-- The constant `C_s = max(1, √(2K₀((1 + C_L r_*²)C_phys² + C_TP)))`. -/
def _root_.Curvature.Aggregation.PhysicalChoices.scalarConstant (C : PhysicalChoices p) (CTP : ℝ) :
    ℝ := max 1 (√(2 * C.caps.K₀ * C.cellConstant CTP))

theorem cellConstant_nonneg {CTP : ℝ} (hT : 0 ≤ CTP) : 0 ≤ C.cellConstant CTP := by
  have h1 : 0 ≤ C.caps.lattice := sq_nonneg _
  exact add_nonneg (by positivity) hT

/-- The estimate for a datum on the cell of one macrocap. -/
theorem cell_estimate (hη : η ≤ C.tests.ηsym) {CTP : ℝ} (T : D.SignedTest CTP) {m j : ℕ}
    {k : Fin C.caps.K₀} {h : Space → ℂ} (d : Datum ((D.system j).cell ((D.system j).Ω k)) h) :
    eLpNorm (D.synth (fun x θ => (D.amplitude m x θ : ℂ)) h) 2 D.dV ≤
      ENNReal.ofReal (√(C.cellConstant CTP) * D.e m) * eLpNorm h 2 volume := by
  classical
  set K := D.system j with hK
  set s := K.centres (K.Ω k) with hs
  have dA : Datum (annulus (2^j)) h := d.mono (K.cell_subset _)
  have hm (ν : Sphere) (hν : ν ∈ s) : MemLp (D.V j m h ν) 2 D.dV := T.memLp m j k h d ν hν
  let W : Sphere → Lp ℂ 2 D.dV := fun ν => if hν : ν ∈ s then (hm ν hν).toLp else 0
  have hW (ν : Sphere) (hν : ν ∈ s) : W ν = (hm ν hν).toLp := dif_pos hν
  have hWe (ν : Sphere) (hν : ν ∈ s) : W ν =ᵐ[D.dV] D.V j m h ν := by
    rw [hW ν hν]
    exact (hm ν hν).coeFn_toLp
  set N := (eLpNorm h 2 volume).toReal with hN
  have hb : 0 ≤ C.tests.phys := zero_le_one.trans C.tests.one_le_phys
  have he := (D.e_pos m).le
  -- the individual norms
  have h1 : ∑ ν ∈ s, ‖W ν‖ ^ 2 ≤ (C.tests.phys * D.e m) ^ 2 * N ^ 2 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (K.centres_mass (K.Ω k) dA) (sq_nonneg _))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ν hν => ?_
    rw [← mul_pow,hW ν hν,Lp.norm_toLp]
    refine pow_le_pow_left₀ ENNReal.toReal_nonneg ?_ 2
    exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg (mul_nonneg hb he) (K.γ_nonneg h ν))
      ((D.bounds hη).caps j m k h d ν hν)
  -- the separated pairs
  have h2 : ∑ z ∈ K.separatedPairs (K.Ω k), SpectralSum.doubleRe W z ≤
      CTP * D.e m ^ 2 * N ^ 2 := by
    refine le_trans (Finset.sum_le_sum fun z hz => ?_) (T.pairs m j k h d)
    induction z with
    | h a b =>
      obtain ⟨ha,hb,-⟩ := CapSystem.mem_separatedPairs.mp hz
      refine le_of_eq ?_
      rw [SpectralSum.doubleRe_mk,D.capPair_mk,L2.inner_def,← Complex.conj_re,← integral_conj]
      congr 2
      refine integral_congr_ae ?_
      filter_upwards [hWe a ha,hWe b hb] with x h3 h4
      rw [h3,h4,RCLike.inner_apply,map_mul,Complex.conj_conj,mul_comm]
  have h3 := SpectralSum.cell_sum s W (E := K.neighbourPairs (K.Ω k))
    (P := K.separatedPairs (K.Ω k)) Finset.sdiff_disjoint
    (Finset.sdiff_union_of_subset fun z hz => by
      induction z with
      | h a b =>
        obtain ⟨ha,hb,hab,-⟩ := CapSystem.mem_separatedPairs.mp hz
        exact Finset.mem_filter.mpr ⟨Finset.mk_mem_sym2_iff.mpr ⟨ha,hb⟩,
          fun h => hab (Sym2.mk_isDiag_iff.mp h)⟩)
    (fun ν _ => K.neighbour_card (K.Ω k) ν) h2
  have h4 : ‖∑ ν ∈ s, W ν‖ ≤ √(C.cellConstant CTP) * D.e m * N := by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [mul_pow,mul_pow,Real.sq_sqrt (cellConstant_nonneg T.nonneg),PhysicalChoices.cellConstant]
    have h5 : 0 ≤ C.caps.lattice := sq_nonneg _
    have h6 := mul_le_mul_of_nonneg_left h1
      (by positivity : 0 ≤ 1 + C.caps.lattice * C.caps.r ^ 2)
    linarith
  -- the field is the sum of the cap fields
  have h5 : D.synth (fun x θ => (D.amplitude m x θ : ℂ)) h =ᵐ[D.dV] ⇑(∑ ν ∈ s, W ν) := by
    have h6 : ∀ᵐ x ∂D.dV, ∀ ν ∈ s, W ν x = D.V j m h ν x :=
      (ae_ball_iff s.countable_toSet).mpr hWe
    filter_upwards [Lp.coeFn_finsetSum s W,h6,D.bulk_mem] with x h7 h8 hx
    rw [h7,Finset.sum_apply,Finset.sum_congr rfl h8]
    refine (D.synth_sum s hx ((D.amplitude_smooth m).ofReal.fibre hx)
      (h := fun ν => angularMul (K.η ν) h) (fun ν hν => ?_) (K.centres_sum d)).symm
    exact (K.weighted_datum (K.mem_centres.mp hν).1 dA).integrable CapSystem.annulus_two
  rw [eLpNorm_congr_ae h5,← Lp.enorm_def,← ofReal_norm]
  refine (ENNReal.ofReal_le_ofReal h4).trans_eq ?_
  rw [ENNReal.ofReal_mul (by positivity),hN,ENNReal.ofReal_toReal d.square.eLpNorm_ne_top]

/-- `(∑_k x_k)² ≤ K₀ ∑_k x_k²` for the norms of the restrictions to the cells. -/
theorem cells_norm {j : ℕ} {h : Space → ℂ} (d : Datum (annulus (2^j)) h) :
    ∑ k, eLpNorm ((D.system j).restrict k h) 2 volume ≤
      ENNReal.ofReal (√C.caps.K₀) * eLpNorm h 2 volume := by
  set K := D.system j
  have h1 (k : Fin C.caps.K₀) : eLpNorm (K.restrict k h) 2 volume ≠ ⊤ :=
    (K.restrict_datum d k).square.eLpNorm_ne_top
  have h2 : (∑ k, (eLpNorm (K.restrict k h) 2 volume).toReal) ^ 2 ≤
      C.caps.K₀ * (eLpNorm h 2 volume).toReal ^ 2 := by
    refine (sq_sum_le_card_mul_sum_sq (s := Finset.univ)).trans_eq ?_
    rw [Finset.card_univ,Fintype.card_fin,← ENNReal.toReal_pow,← K.restrict_norm d,
      ENNReal.toReal_sum fun k _ => ENNReal.pow_ne_top (h1 k)]
    simp only [ENNReal.toReal_pow]
  have h3 : ∑ k, (eLpNorm (K.restrict k h) 2 volume).toReal ≤
      √C.caps.K₀ * (eLpNorm h 2 volume).toReal := by
    refine (sq_le_sq₀ (Finset.sum_nonneg fun k _ => ENNReal.toReal_nonneg)
      (by positivity)).mp ?_
    rwa [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [← ENNReal.toReal_sum fun k _ => h1 k] at h3
  rw [← ENNReal.ofReal_toReal (ENNReal.sum_ne_top.mpr fun k _ => h1 k)]
  refine (ENNReal.ofReal_le_ofReal h3).trans_eq ?_
  rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _),ENNReal.ofReal_toReal d.square.eLpNorm_ne_top]

/-- The estimate for a Borel datum on the annulus, for the scalar operator with `a_m = χ₀cβ^m`. -/
theorem scalar_data (hη : η ≤ C.tests.ηsym) {CTP : ℝ} (T : D.SignedTest CTP) {m j : ℕ}
    {h : Space → ℂ} (d : Datum (annulus (2^j)) h) :
    eLpNorm (D.synth (fun x θ => (D.aSymbol m x θ : ℂ)) h) 2 D.dV₀ ≤
      ENNReal.ofReal (C.scalarConstant CTP * D.e m) * eLpNorm h 2 volume := by
  set K := D.system j
  let F (k : Fin C.caps.K₀) : ℝ × Space → ℂ :=
    D.synth (fun x θ => (D.amplitude m x θ : ℂ)) (K.restrict k h)
  have hF (k : Fin C.caps.K₀) : AEStronglyMeasurable (F k) D.dV :=
    (D.slab_aesm (D.synth_regular (δ := 2^j/2) (A := 2*2^j) (by positivity)
      (D.amplitude_smooth m).ofReal ((K.restrict_datum d k).mono
        (K.cell_subset _))).1.continuousOn).2
  have he := (D.e_pos m).le
  have hM : 0 ≤ C.cellConstant CTP := cellConstant_nonneg T.nonneg
  -- the sum over the cells
  have h1 : eLpNorm (D.synth (fun x θ => (D.amplitude m x θ : ℂ)) h) 2 D.dV ≤
      ENNReal.ofReal (√(C.cellConstant CTP) * D.e m) *
        (ENNReal.ofReal (√C.caps.K₀) * eLpNorm h 2 volume) := by
    have h2 : D.synth (fun x θ => (D.amplitude m x θ : ℂ)) h =ᵐ[D.dV] ∑ k, F k := by
      filter_upwards [D.bulk_mem] with x hx
      rw [Finset.sum_apply]
      exact (D.synth_sum Finset.univ hx ((D.amplitude_smooth m).ofReal.fibre hx)
        (fun k _ => ((K.restrict_datum d k).mono (K.cell_subset _)).integrable
          CapSystem.annulus_two) (K.restrict_apply_sum (F := id) rfl d)).symm
    rw [eLpNorm_congr_ae h2]
    refine (eLpNorm_sum_le (fun k _ => hF k) one_le_two).trans ?_
    refine (Finset.sum_le_sum fun k _ => cell_estimate hη T (K.restrict_datum d k)).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_right (cells_norm d) _
  -- the passage from `dV` to `dV₀`
  have h3 : eLpNorm (D.synth (fun x θ => (D.aSymbol m x θ : ℂ)) h) 2 D.dV₀ =
      eLpNorm (D.synth (fun x θ => (D.amplitude m x θ : ℂ)) h) 2 D.dV₀ := by
    refine eLpNorm_congr_norm_ae (D.flat_mem.mono fun x hx => ?_)
    rw [D.synth_symbol hx m h,norm_neg]
  rw [h3]
  refine (D.flat_norm_le _).trans ((mul_le_mul_right h1 _).trans ?_)
  rw [← mul_assoc,← mul_assoc,← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
    ← ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  have h4 : √2 * (√(C.cellConstant CTP) * D.e m) * √C.caps.K₀ =
      √(2 * C.caps.K₀ * C.cellConstant CTP) * D.e m := by
    rw [Real.sqrt_mul (by positivity),Real.sqrt_mul zero_le_two]
    ring
  rw [h4]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) he

/-- **Lemma** `st:fd147-1:scalar-annulus`. The constant depends only on the fixed choices and on
`C_TP`. The input is a class of `L²(dξ)` which vanishes almost everywhere off
`𝒜_Λ = {Λ/2 ≤ |ξ| ≤ 2Λ}`, `Λ = 2^j`, and the norm of the output is the one of
`L²([0,S] × ℝ³,dV₀)` of the observer length. -/
theorem scalar_annulus (C : PhysicalChoices p) {CTP : ℝ} (_ : 0 ≤ CTP) : ∃ Cs : ℝ, 1 ≤ Cs ∧
    ∀ {S η : ℝ} (D : PhysicalData C S η), η ≤ C.tests.ηsym → D.SignedTest CTP →
      ∀ (m j : ℕ) (h : Space → ℂ), MemLp h 2 volume →
        (∀ᵐ ξ, ξ ∉ annulus (2^j) → h ξ = 0) →
          eLpNorm (fun x => Optical.PhaseSlab.size D.datum.slab x (D.innerOp m 0 h x)) 2 D.dV₀ ≤
            ENNReal.ofReal (Cs * D.e m) * eLpNorm h 2 volume := by
  refine ⟨C.scalarConstant CTP,le_max_left _ _,fun D hη T m j h hh h0 => ?_⟩
  obtain ⟨g,hg,he⟩ := SpectralSum.exists_band_datum (δ := 2^j/2) (A := 2*2^j) (hh.toLp h) (by
    filter_upwards [hh.coeFn_toLp,h0] with ξ h1 h2 h3 using h1.trans (h2 h3))
  have h1 : h =ᵐ[volume] g := (he.trans hh.coeFn_toLp).symm
  have dg : Datum (annulus (2^j)) g := hg
  rw [eLpNorm_congr_ae h1]
  refine le_trans (le_of_eq (eLpNorm_congr_norm_ae (D.flat_mem.mono fun x hx => ?_)))
    (scalar_data hη T dg)
  rw [Real.norm_of_nonneg (Optical.PhaseSlab.size_nonneg _ _),D.innerOp_eq,D.synth_congr h1,
    ← D.innerOp_eq]
  exact D.inner_length_zero hx (dg.integrable CapSystem.annulus_two) m

end PhysicalData

end Curvature.Aggregation
