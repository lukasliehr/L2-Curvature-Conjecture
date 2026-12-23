import Curvature.Aggregation.CapInputs.Profiles
import Curvature.Aggregation.CapInputs.ScalarPair

/-!
# The radial data and the measurability of the scalar caps

The assertions of Definition `st:fm144-1:scalar-cap-input`. The multiplier `(λ/Λ)^(-i)` on the
annulus is at most `4`, so `v_i` satisfies both hypotheses of Lemma `st:coarea:radial-plancherel`
with explicit bounds, and its Borel transform is the one of the caps. Equivalent data have the same
transforms at every level off one null set of angles. The caps of Borel symbols are Borel, also in
the label charts, and absolute convergence at a point does not depend on the basis in which the
components are taken.
-/

open Filter Set MeasureTheory Metric Module
open scoped ContDiff Manifold Topology ENNReal
noncomputable section

namespace Curvature.Aggregation.CapInputs

open Angular (Space Sphere σ)
open Initial.RadialPlancherel (Multiplier Positive Data extend input profile Z φ)
open Optical Optical.AngularGeometry
open Optical.NormalData (Event)
open Tensor (ComplexTensor complexComponents transition)
open TransportCap (Array SliceFrame Plane power rank complex_transition)

variable {S Kg : ℝ}

/-! ### The radial data -/

namespace AnnularDatum

variable (h : AnnularDatum)

/-- The multiplier `(λ/Λ)^(-i)` on the annulus, zero elsewhere. -/
def multiplier (i : ℤ) : Multiplier := fun r =>
  if r.val ∈ Icc (h.Λ / 2) (2 * h.Λ) then (((r.val / h.Λ) ^ (-i) : ℝ) : ℂ) else 0

theorem multiplier_measurable (i : ℤ) : Measurable (h.multiplier i) := by
  have h₁ : Measurable fun r : Positive => (((r.val / h.Λ) ^ (-i) : ℝ) : ℂ) :=
    Complex.measurable_ofReal.comp ((measurable_subtype_coe.div_const _).pow_const (-i))
  exact Measurable.ite (measurable_subtype_coe measurableSet_Icc) h₁ measurable_const

/-- The multipliers with `i = 0,1,2` are at most four. -/
theorem multiplier_le {i : ℤ} (hi : i ∈ Icc (0:ℤ) 2) (r : Positive) :
    ‖h.multiplier i r‖ ≤ 4 := by
  unfold multiplier
  split_ifs with hr
  · have hΛ := ScalarPair.Λ_pos h
    have h₁ : 1/2 ≤ r.val / h.Λ := by
      rw [le_div_iff₀ hΛ]
      linarith [hr.1]
    have h₀ : 0 < r.val / h.Λ := by linarith
    have h₂ : (r.val / h.Λ)⁻¹ ≤ 2 := by
      rw [show (2:ℝ) = (1/2)⁻¹ by norm_num]
      exact inv_anti₀ (by norm_num) h₁
    have h₃ : 0 < (r.val / h.Λ)⁻¹ := inv_pos.mpr h₀
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (zpow_pos h₀ _),zpow_neg,← inv_zpow]
    obtain ⟨h₄,h₅⟩ := hi
    interval_cases i
    · norm_num
    · rw [zpow_one]
      linarith
    · rw [zpow_ofNat]
      nlinarith
  · norm_num

/-- The input of the radial lemma is the datum `v_i` of the caps. -/
theorem input_eq (c : WeightedCap h) (i : ℤ) : input (h.multiplier i) h.v = c.datum.h (-i) := by
  funext ξ
  by_cases hξ : ‖ξ‖ ∈ Icc (h.Λ / 2) (2 * h.Λ)
  · have h₀ : 0 < ‖ξ‖ := lt_of_lt_of_le (half_pos (ScalarPair.Λ_pos h)) hξ.1
    have h₁ : extend (h.multiplier i) ‖ξ‖ = h.multiplier i ⟨‖ξ‖,h₀⟩ :=
      (Initial.RadialPlancherel.extension (h.multiplier_measurable i)).2.1 ⟨‖ξ‖,h₀⟩
    rw [input,h₁,multiplier,if_pos hξ]
    rfl
  · have h₁ : h.v ξ = 0 := h.annular ξ hξ
    rw [input,h₁,mul_zero]
    exact (mul_eq_zero_of_right _ h₁).symm

theorem datum : Spectral.Datum (Spectral.annulus h.Λ) h.v where
  borel := h.borel
  off ξ hξ := h.annular ξ hξ
  square := h.square

/-- The two integrals required in the radial lemma. The first one is at most
`4 |𝒜_Λ|^(1/2) ‖v‖₂` and the second one at most `64 Λ² ‖v‖₂²`. -/
theorem radial_data {i : ℤ} (hi : i ∈ Icc (0:ℤ) 2) :
    Data (h.multiplier i) h.v ∧
    ∫⁻ ξ, ‖input (h.multiplier i) h.v ξ‖ₑ ≤
      4 * volume (Spectral.annulus h.Λ) ^ (1/2 : ℝ) * eLpNorm h.v 2 volume ∧
    ∫⁻ ξ, ‖Initial.RadialPlancherel.weighted (h.multiplier i) h.v ξ‖ₑ ^ 2 ≤
      ENNReal.ofReal (64 * h.Λ ^ 2) * eLpNorm h.v 2 volume ^ 2 := by
  have hm : ∀ ξ ∈ Spectral.annulus h.Λ, ‖extend (h.multiplier i) ‖ξ‖‖ ≤ 4 := by
    intro ξ hξ
    have h₀ : 0 < ‖ξ‖ := lt_of_lt_of_le (half_pos (ScalarPair.Λ_pos h)) hξ.1
    rw [(Initial.RadialPlancherel.extension (h.multiplier_measurable i)).2.1 ⟨‖ξ‖,h₀⟩]
    exact h.multiplier_le hi _
  obtain ⟨h₁,h₂,h₃⟩ := Background.annulus_data (R := 2 * h.Λ) (fun _ hξ => hξ.2)
    (h.multiplier_measurable i) h.datum hm
  have h₄ : ENNReal.ofReal 4 = 4 := by norm_num
  refine ⟨h₁,?_,?_⟩
  · rw [h₄,← mul_assoc] at h₂
    exact h₂
  · have hΛ : 0 ≤ 2 * h.Λ := by linarith [ScalarPair.Λ_pos h]
    rw [← TransportCap.square_norm]
    refine (pow_le_pow_left' h₃ 2).trans_eq ?_
    rw [← mul_assoc,← ENNReal.ofReal_mul hΛ,mul_pow,← ENNReal.ofReal_pow (by linarith)]
    congr 2
    ring

private theorem profile_input {m m' : Multiplier} {f g : Space → ℂ}
    (he : input m f = input m' g) : Z m f = Z m' g ∧ profile m f = profile m' g := by
  have h₁ : φ m f = φ m' g := by
    funext w r
    exact congrArg (fun F : Space → ℂ => r ^ 2 • F (r • w.val)) he
  have h₂ : Z m f = Z m' g := by
    unfold Z Initial.RadialPlancherel.mass Initial.RadialPlancherel.energy
    rw [h₁]
  refine ⟨h₂,?_⟩
  unfold profile
  rw [h₁,h₂]

/-- The transform `F_i` of the caps is the Borel representative of the radial lemma for the
multiplier `(λ/Λ)^(-i)`. It is Borel in the level and the angle and zero at every level on the
exceptional angles. -/
theorem transform (c : WeightedCap h) (i : ℤ) :
    (∀ θ s, c.datum.F (-i) θ s = profile (h.multiplier i) h.v θ s) ∧
    (∀ θ, θ ∈ Z (h.multiplier i) h.v ↔ ¬ c.datum.mass (-i) θ < ⊤) ∧
    (∀ θ ∈ Z (h.multiplier i) h.v, ∀ s, c.datum.F (-i) θ s = 0) ∧
    Measurable fun z : Sphere × ℝ => c.datum.F (-i) z.1 z.2 := by
  have h₁ : input 1 (c.datum.h (-i)) = c.datum.h (-i) := by
    funext ξ
    by_cases hξ : ξ = 0
    · have h₂ : c.datum.h (-i) 0 = 0 := by
        refine TransportCap.Datum.h_off fun h₃ => ?_
        have h₄ := c.datum.annulus_pos h₃
        rw [norm_zero] at h₄
        exact h₄.false
      rw [hξ,input,h₂,mul_zero]
    · exact Initial.RadialPlancherel.input_one _ hξ
  obtain ⟨h₂,h₃⟩ := profile_input ((h.input_eq c i).trans h₁.symm)
  have h₄ (θ : Sphere) : θ ∈ Z (h.multiplier i) h.v ↔ ¬ c.datum.mass (-i) θ < ⊤ := by
    rw [h₂,good_iff,not_not]
    rfl
  refine ⟨fun θ s => ?_,h₄,fun θ hθ s => ?_,c.datum.F_borel (-i)⟩
  · rw [h₃]
    exact radial_eq c.datum (-i) θ s
  · rw [TransportCap.Datum.F_bad ((h₄ θ).mp hθ)]
    rfl

/-- Equivalent data have the same transforms for every level and all three radial data, off a
single null set of angles. -/
theorem equivalent {h h' : AnnularDatum} (hj : h.j = h'.j) (he : h.v =ᵐ[volume] h'.v) :
    ∀ᵐ θ ∂σ, ∀ i ∈ Icc (0:ℤ) 2, ∀ s,
      profile (h.multiplier i) h.v θ s = profile (h'.multiplier i) h'.v θ s := by
  have hm (i : ℤ) : h'.multiplier i = h.multiplier i := by
    unfold multiplier Λ
    rw [hj]
  have h₁ : ∀ᵐ θ ∂σ, ∀ i : ℤ, i ∈ Icc (0:ℤ) 2 → ∀ s,
      profile (h.multiplier i) h.v θ s = profile (h'.multiplier i) h'.v θ s := by
    refine ae_all_iff.mpr fun i => ?_
    by_cases hi : i ∈ Icc (0:ℤ) 2
    · rw [hm]
      exact ((h.radial_data hi).1.profile_congr h'.borel he).mono fun _ h₂ _ => h₂
    · exact .of_forall fun _ h₂ => absurd h₂ hi
  exact h₁

end AnnularDatum

/-! ### Borel caps -/

/-- Functions which are Borel on the slab are strongly measurable for every measure carried by it,
in particular for the volume and the faces. -/
theorem slab_strongly {W : Type*} [TopologicalSpace W] [TopologicalSpace.PseudoMetrizableSpace W]
    [SecondCountableTopology W] [MeasurableSpace W] [OpensMeasurableSpace W] [Zero W]
    {μ : Measure Event} (hμ : ∀ᵐ q ∂μ, q.1 ∈ Icc 0 S) {Y : Event → W}
    (hY : Measurable ((Icc 0 S ×ˢ univ).restrict Y)) : AEStronglyMeasurable Y μ :=
  ⟨(Icc 0 S ×ˢ univ).indicator Y,(TransportCap.extend_measurable (measurableSet_Icc.prod .univ)
    hY).stronglyMeasurable,hμ.mono fun q hq =>
      (indicator_of_mem (show q ∈ Icc 0 S ×ˢ (univ : Set Space) from ⟨hq,mem_univ _⟩) Y).symm⟩

namespace ChartedSlab

variable (G : ChartedSlab S Kg)

theorem dV_mem : ∀ᵐ q ∂G.dV, q.1 ∈ Icc 0 S :=
  ae_iff.mpr (measure_mono_null (fun q (hq : ¬ q.1 ∈ Icc 0 S)
    (h : q ∈ Icc 0 S ×ˢ (univ : Set Space)) => hq h.1) G.family.dV_compl)

theorem face_mem (v : ℝ) (θ : Sphere) :
    ∀ᵐ q ∂G.face v θ, q.1 ∈ Icc 0 S ∧ G.phase.phase θ q = v := by
  have h := G.family.face_mem v θ
  rwa [G.face_eq] at h

/-- Lengths, products and all Borel contractions of functions which are Borel on the slab are
Borel on the slab, and their pullbacks by the label charts are Borel in time and labels. -/
theorem contraction_borel {W W' Z : Type*} [MeasurableSpace W] [MeasurableSpace W']
    [MeasurableSpace Z] {Y : Event → W} {Y' : Event → W'}
    (hY : Measurable ((Icc 0 S ×ˢ univ).restrict Y))
    (hY' : Measurable ((Icc 0 S ×ˢ univ).restrict Y')) {Φ : Event × W × W' → Z}
    (hΦ : Measurable Φ) :
    Measurable ((Icc 0 S ×ˢ univ).restrict fun q => Φ (q,Y q,Y' q)) ∧
    ∀ θ, Measurable fun z => Φ ((G.charts.chart θ).slide z,Y ((G.charts.chart θ).slide z),
      Y' ((G.charts.chart θ).slide z)) := by
  have h : Measurable ((Icc 0 S ×ˢ univ).restrict fun q => Φ (q,Y q,Y' q)) :=
    hΦ.comp (measurable_subtype_coe.prodMk (hY.prodMk hY'))
  exact ⟨h,fun θ => (G.charts.chart θ).pull_measurable h⟩

/-- On the slab the powers `b^r` with `|r| ≤ 3` lie in `(0,8]`. -/
theorem lapse_power {q : Event} (hq : q.1 ∈ Icc 0 S) (θ : Sphere) {r : ℤ}
    (hr : r ∈ Icc (-3:ℤ) 3) : 0 < G.phase.b q θ ^ r ∧ G.phase.b q θ ^ r ≤ 8 := by
  obtain ⟨h₁,h₂⟩ := G.b_mem hq θ
  have h₀ : 0 < G.phase.b q θ := by linarith
  have h₃ : (G.phase.b q θ)⁻¹ ≤ 2 := by
    rw [show (2:ℝ) = (1/2)⁻¹ by norm_num]
    exact inv_anti₀ (by norm_num) h₁
  have h₄ {n : ℕ} (hn : n ≤ 3) : (2:ℝ) ^ n ≤ 8 :=
    (pow_le_pow_right₀ one_le_two hn).trans_eq (by norm_num)
  refine ⟨zpow_pos h₀ r,?_⟩
  obtain ⟨n,rfl | rfl⟩ := r.eq_nat_or_neg
  · rw [zpow_natCast]
    exact (pow_le_pow_left₀ h₀.le (by linarith) n).trans (h₄ (by exact_mod_cast hr.2))
  · rw [zpow_neg,zpow_natCast,← inv_pow]
    exact (pow_le_pow_left₀ (inv_pos.mpr h₀).le h₃ n).trans (h₄ (by have := hr.1; omega))

end ChartedSlab

namespace ChordCap

variable {G : ChartedSlab S Kg} {h : AnnularDatum} {K : ℝ} (c : ChordCap G h K)
    (e : SliceFrame G.slab)

section Values

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] (a : ℤ) (k : ℕ)
    (X : Event → Sphere → W) (q : Event)

/-- The density `η_ν(ω) (X_ω ⊗ w_ω^{⊗k}) F_a(u_ω,ω)` of the cap. -/
def density (θ : Sphere) : PiLp 2 fun _ : Fin k → Fin 3 => W :=
  ((c.η θ : ℂ) * c.datum.F a θ (G.phase.phase θ q)) • power k (e.vector q (c.w q θ)) (X q θ)

/-- The cap is the angular Bochner integral of its density. -/
theorem signed_eq : c.signed e a k X q = ∫ θ in c.cap, c.density e a k X q θ ∂σ := rfl

/-- For `k = 0` the tensor power is one. -/
theorem density_zero (θ : Sphere) (I : Fin 0 → Fin 3) : c.density e a 0 X q θ I =
    ((c.η θ : ℂ) * c.datum.F a θ (G.phase.phase θ q)) • X q θ := by
  change ((c.η θ : ℂ) * c.datum.F a θ (G.phase.phase θ q)) •
    (((∏ j : Fin 0, e.vector q (c.w q θ) (I j) : ℝ) : ℂ) • X q θ) = _
  rw [Finset.prod_of_isEmpty,Complex.ofReal_one,one_smul]

/-- The cap vanishes where the angular integral is not absolutely convergent. -/
theorem signed_zero (hq : ¬ IntegrableOn (c.density e a k X q) c.cap σ) :
    c.signed e a k X q = 0 := integral_undef hq

variable [FiniteDimensional ℂ W] [MeasurableSpace W] [BorelSpace W] {X}

/-- The caps of a jointly Borel symbol are Borel on the slab, and so is the integral of the lengths
of the densities. The angular integral converges absolutely where the latter is finite. -/
theorem cap_borel (hX : (c.capData.operator e).Borel X) :
    Measurable ((Icc 0 S ×ˢ univ).restrict (c.signed e a k X)) ∧
    Measurable ((Icc 0 S ×ˢ univ).restrict fun q => ∫⁻ θ in c.cap, ‖c.density e a k X q θ‖ₑ ∂σ) ∧
    ∀ q : Event, q.1 ∈ Icc 0 S → (IntegrableOn (c.density e a k X q) c.cap σ ↔
      ∫⁻ θ in c.cap, ‖c.density e a k X q θ‖ₑ ∂σ < ⊤) := by
  have h₁ : (fun q => ∫⁻ θ in c.cap, ‖c.density e a k X q θ‖ₑ ∂σ) =
      (c.capData.operator e).absolute a k X :=
    funext fun q => lintegral_congr fun θ =>
      TransportCap.Operator.integrand_norm (o := c.capData.operator e) q θ
  refine ⟨TransportCap.Operator.signed_borel hX,?_,fun q hq => ?_⟩
  · rw [h₁]
    exact TransportCap.Operator.absolute_borel hX
  · rw [congrFun h₁ q]
    exact TransportCap.Operator.integrable_iff hX (x := q) ⟨hq,mem_univ _⟩

end Values

/-- The symbols `b^r f` are jointly Borel. -/
theorem weighted_borel (F : SymbolData G) (r : ℤ) :
    (c.capData.operator e).Borel (F.weighted r) := by
  have hs : Optical.PhaseSlab.space (Time.Domain.closedInterval G.pos) Space ×ˢ c.cap ⊆
      Optical.PhaseSlab.space (Time.Domain.closedInterval G.pos) Space ×ˢ (univ : Set Sphere) :=
    prod_mono subset_rfl (subset_univ _)
  have h₁ := (TransportCap.joint_borel F.f_joint).comp (measurable_inclusion hs)
  have h₂ := (TransportCap.joint_borel (Optical.PhaseSlab.joint_b (P := G.phase))).comp
    (measurable_inclusion hs)
  exact Complex.measurable_ofReal.comp ((h₂.pow_const r).mul h₁)

end ChordCap

/-! ### Components in an arbitrary basis -/

section Components

variable (b b' : Basis (Fin 3) ℝ Space)

/-- The components of `w^{⊗k} ⊗ T` in the basis `b`. -/
def basisPower (k : ℕ) {r s : ℕ} (w : Space) (T : ComplexTensor Space r s) :
    PiLp 2 fun _ : Fin k → Fin 3 => Array r s :=
  power k (WithLp.toLp 2 fun i => b.repr w i) (WithLp.toLp 2 (complexComponents b T))

/-- A change of basis acts on the components by a linear map which depends only on the two bases
and the tensor types. -/
theorem exists_basis_change (k r s : ℕ) :
    ∃ L : (PiLp 2 fun _ : Fin k → Fin 3 => Array r s) →L[ℂ]
        PiLp 2 fun _ : Fin k → Fin 3 => Array r s,
      ∀ (w : Space) (T : ComplexTensor Space r s),
        L (basisPower b k w T) = basisPower b' k w T := by
  let m (I J : Fin k → Fin 3) : ℂ := ((∏ l, b'.repr (b (J l)) (I l) : ℝ) : ℂ)
  let n (N M : Tensor.Index (Fin 3) r s) : ℂ :=
    (((∏ i, transition b b' (N.1 i) (M.1 i)) * ∏ j, transition b' b (M.2 j) (N.2 j) : ℝ) : ℂ)
  let L : (PiLp 2 fun _ : Fin k → Fin 3 => Array r s) →ₗ[ℂ]
      PiLp 2 fun _ : Fin k → Fin 3 => Array r s :=
    { toFun := fun Z => WithLp.toLp 2 fun I => WithLp.toLp 2 fun N =>
        ∑ J, ∑ M, m I J * n N M * Z J M
      map_add' := fun Z Z' => by
        ext I N
        simp only [PiLp.add_apply,mul_add,Finset.sum_add_distrib]
      map_smul' := fun z Z => by
        ext I N
        simp only [PiLp.smul_apply,smul_eq_mul,Finset.mul_sum,RingHom.id_apply]
        exact Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun M _ => by ring }
  refine ⟨LinearMap.toContinuousLinearMap L,fun w T => ?_⟩
  ext I N
  have h₁ (i : Fin 3) : b'.repr w i = ∑ j, b'.repr (b j) i * b.repr w j := by
    conv_lhs => rw [← b.sum_repr w]
    simp only [map_sum,map_smul,Finsupp.coe_finsetSum,Finset.sum_apply,Finsupp.smul_apply,
      smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have h₂ : ((∏ l, b'.repr w (I l) : ℝ) : ℂ) =
      ∑ J : Fin k → Fin 3, m I J * ((∏ l, b.repr w (J l) : ℝ) : ℂ) := by
    simp only [m,← Complex.ofReal_mul,← Complex.ofReal_sum,h₁,← Finset.prod_mul_distrib]
    rw [Finset.prod_univ_sum,Fintype.piFinset_univ]
  change ∑ J, ∑ M, m I J * n N M * (((∏ l, b.repr w (J l) : ℝ) : ℂ) * complexComponents b T M) =
    ((∏ l, b'.repr w (I l) : ℝ) : ℂ) * complexComponents b' T N
  rw [h₂,complex_transition b b' T N,Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun M _ => mul_mul_mul_comm _ _ _ _

variable {G : ChartedSlab S Kg} {h : AnnularDatum} {K : ℝ} (c : ChordCap G h K)
    (e : SliceFrame G.slab)

/-- Absolute convergence of a tensor cap at a point is the same in the components of every basis,
in particular in normal components. The caps correspond under the change of basis. -/
theorem ChordCap.components {r s : ℕ} (a : ℤ) (k : ℕ) (X : Event → Sphere → ComplexTensor Space r s)
    {q : Event} (hq : q.1 ∈ Icc 0 S) :
    let I (θ : Sphere) := ((c.η θ : ℂ) * c.datum.F a θ (G.phase.phase θ q)) •
      basisPower b k (c.w q θ) (X q θ)
    let I₀ := c.density e a k (c.capData.array e X) q
    (IntegrableOn I c.cap σ ↔ IntegrableOn I₀ c.cap σ) ∧
    ∃ L : (PiLp 2 fun _ : Fin k → Fin 3 => Array r s) →L[ℂ]
        PiLp 2 fun _ : Fin k → Fin 3 => Array r s,
      (∀ w T, L (basisPower (e.basis q) k w T) = basisPower b k w T) ∧
      ∫ θ in c.cap, I θ ∂σ = L (c.signed e a k (c.capData.array e X) q) := by
  intro I I₀
  obtain ⟨L,hL⟩ := exists_basis_change (e.basis q) b k r s
  obtain ⟨L',hL'⟩ := exists_basis_change b (e.basis q) k r s
  have h₀ (θ : Sphere) : I₀ θ = ((c.η θ : ℂ) * c.datum.F a θ (G.phase.phase θ q)) •
      basisPower (e.basis q) k (c.w q θ) (X q θ) := by
    have h₁ : e.vector q (c.w q θ) = WithLp.toLp 2 fun i => (e.basis q).repr (c.w q θ) i :=
      PiLp.ext fun i => e.vector_coord hq (c.w q θ) i
    change _ • power k (e.vector q (c.w q θ)) (e.tensor q (X q θ)) = _
    rw [h₁]
    rfl
  have h₁ (θ : Sphere) : L (I₀ θ) = I θ := by rw [h₀,map_smul,hL]
  have h₂ (θ : Sphere) : L' (I θ) = I₀ θ := by rw [h₀,map_smul,hL']
  have h₃ : IntegrableOn I c.cap σ ↔ IntegrableOn I₀ c.cap σ :=
    ⟨fun h => (L'.integrable_comp h).congr (.of_forall h₂),
      fun h => (L.integrable_comp h).congr (.of_forall h₁)⟩
  refine ⟨h₃,L,hL,?_⟩
  rw [c.signed_eq]
  by_cases hi : IntegrableOn I₀ c.cap σ
  · rw [← L.integral_comp_comm hi]
    exact integral_congr_ae (.of_forall fun θ => (h₁ θ).symm)
  · rw [integral_undef hi,map_zero]
    exact integral_undef fun h => hi (h₃.mp h)

end Components

end Curvature.Aggregation.CapInputs
