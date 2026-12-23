import Curvature.Aggregation.CompactEstimates.TensorSlots
import Curvature.Aggregation.CompactSpatial.Currents

/-!
# The rows of the spatial current

For Lemma `st:fd140-2:compact-estimates`. Let `μ` be the volume `dV` or the volume of a slice, `A`
and `A'` jointly smooth scalars on the cylinder of the cutoff, `W = N+N'`, `V = N'-sN`, `h = 1-s²`,
and `T = tr Θ/h + 2sΘ(V,V)/h² + 2s(1+s)α·V/h²`. The products `⟨∇A,W⟩A'/h`, `T A A'` and
`⟨∇log n,W⟩AA'/h` are full contractions of normal monomials with the components of `∇A`, `ΘA`, `αA`
and `∇log n` in a frame of the slices. The inverse degrees are two, two or three, and two. Hence
their pairings are at most `C Λ⁻² θ₀⁻² E L`, `C Λ⁻² θ₀⁻³ E L` and `C Λ⁻² θ₀⁻² E L`, if the products
of the caps are at most `D_m D_n E L` in `L¹(μ)`.
-/

open Filter Set MeasureTheory Module
open scoped ComplexConjugate ENNReal NNReal
noncomputable section

namespace Curvature.Aggregation.CompactEstimates

open Angular (Space Sphere)
open Angular.Assembled (NormalMonomial PairScalar PairVector)
open CapInputs
open CapTransfer (Contraction monomial transferConstant transferConstant_nonneg)
open CompactNormal (CylinderScalar PairMeasure cylinder_bounded single single_continuous
  single_enorm)
open CompactSpatial (currentRate)
open GeometricRows (rowSymbol)
open Optical Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.Canonical (Theta alpha formTrace logGrad logGrad_pair sinSq sumN)
open Chart (Form)
open Optical.NormalData (Event)
open TransportCap (SliceFrame joint_borel)

/-! ### Contractions in a frame -/

/-- The full contraction of a covariant tensor with the components of vectors in a basis. -/
theorem contract_frame {r : ℕ} (b : Basis (Fin 3) ℝ Space) (T : Space [×r]→L[ℝ] ℝ)
    (v : Fin r → Space) :
    ∑ I : Fin r → Fin 3, (∏ i, b.equivFun (v i) (I i)) * T (fun i => b (I i)) = T v := by
  symm
  calc T v = T fun i => ∑ j, b.equivFun (v i) j • b j :=
        congrArg T (funext fun i => (b.sum_equivFun (v i)).symm)
    _ = ∑ I : Fin r → Fin 3, T fun i => b.equivFun (v i) (I i) • b (I i) :=
        T.toMultilinearMap.map_sum fun i j => b.equivFun (v i) j • b j
    _ = _ := Finset.sum_congr rfl fun I _ =>
        T.toMultilinearMap.map_smul_univ (fun i => b.equivFun (v i) (I i)) _

variable {S Kg : ℝ} {G : ChartedSlab S Kg} {κ : GeometryConstants}

/-- The scalar factor of a normal monomial at `s = N·N'`. -/
def scalarFactor {o : ℕ} (T : NormalMonomial o) (g : Space → Space → ℝ) (n n' : Space) : ℝ :=
  (T.scalars.map (PairScalar.eval (g n n'))).prod *
    (T.pairs.map fun p => g (p.1.eval (g n n') n n') (p.2.eval (g n n') n n')).prod /
      ((g n n' - 1) ^ T.a * (1 - g n n' ^ 2) ^ T.b)

/-- The full contraction of a normal monomial with a tensor of the slices. -/
theorem monomial_contract (e : SliceFrame G.slab) {o : ℕ} (T₀ : NormalMonomial o)
    (T : Space [×o]→L[ℝ] ℝ) (q : Event) (θ θ' : Sphere) :
    ∑ I, monomial e T₀ q θ θ' I * T (fun i => e.basis q (I i)) =
      scalarFactor T₀ (fun u v => G.slab.slice q u v) (G.N q θ) (G.N q θ') *
        T fun i => (T₀.slots i).eval (G.slab.slice q (G.N q θ) (G.N q θ')) (G.N q θ)
          (G.N q θ') := by
  rw [← contract_frame (e.basis q),Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [monomial,NormalMonomial.value,scalarFactor]
  ring

/-- The trace of a bilinear form in a frame of the slices. -/
theorem frame_trace (e : SliceFrame G.slab) {q : Event} (hq : q.1 ∈ Icc 0 S) (B : Form Space) :
    formTrace G.slab q B = ∑ i, B (e.basis q i) (e.basis q i) := by
  rw [formTrace,LinearMap.trace_eq_matrix_trace ℝ (e.basis q),Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply,LinearMap.toMatrix_apply]
  refine ((e.ortho q hq).coord _ i).symm.trans ?_
  exact Canonical.endo_pair (D := G.slab) hq B (e.basis q i) (e.basis q i)

/-- The contraction of a monomial with an array at the first angle, with one scalar at the second
angle. -/
def slotSum {ι : Type} [Fintype ι] {o r : ℕ} (c : ℝ) (J : ι → Fin o → Fin 3)
    (i : ι → Fin r → Fin 3) :
    Contraction o (Fin r → Fin 3) (Fin 0 → Fin 3) (Fin 0 → Fin 3) where
  terms := ι
  coeff _ := c
  slot := J
  first := i
  second _ := default
  third _ := default

/-- The value of this contraction for a real array, a scalar and the outside factor one. -/
theorem slotSum_value {ι : Type} [Fintype ι] {o r : ℕ} (c : ℝ) (J : ι → Fin o → Fin 3)
    (i : ι → Fin r → Fin 3) (M : (Fin o → Fin 3) → ℝ) (x : Slots r) (t : (Fin r → Fin 3) → ℝ)
    (hx : ∀ I, x I = (t I : ℂ)) (a : ℝ) : (slotSum c J i).value M x (single a) (single 1) =
      ((c * (∑ k, M (J k) * t (i k)) * a : ℝ) : ℂ) := by
  have h : (slotSum c J i).value M x (single a) (single 1) =
      ∑ k, (c:ℂ) * (M (J k) : ℂ) * (x (i k) * (a:ℂ) * ((1:ℝ) : ℂ)) := rfl
  rw [h,Finset.mul_sum,Finset.sum_mul,Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hx]
  push_cast
  ring

/-- The contraction of a monomial with one free slot with an outside covector, with one scalar at
each angle. -/
def outsideSum : Contraction 1 (Fin 0 → Fin 3) (Fin 0 → Fin 3) (Fin 1 → Fin 3) where
  terms := Fin 1 → Fin 3
  coeff _ := 1
  slot I := I
  first _ := default
  second _ := default
  third I := I

/-! ### The rows for a measure on the slab -/

section Rows

variable (P : GeometryPair κ G) {μ : Measure Event} (hμ : PairMeasure P μ) (e : SliceFrame G.slab)
    {A A' : Event → Sphere → ℝ} (hA' : CylinderScalar P A') {L : ℝ} (hL : 0 ≤ L)
include hμ hA' hL

/-- The pairing of a normal monomial with a tensor at the first angle and a scalar at the second
one. -/
theorem array_row {ι : Type} [Fintype ι] {o r : ℕ} (T₀ : NormalMonomial o) (c : ℝ)
    (J : ι → Fin o → Fin 3) (i : ι → Fin r → Fin 3)
    {T : Event → Sphere → Space [×r]→L[ℝ] ℝ} (hT : CylinderTensor P T)
    {B : Event → Sphere → Sphere → ℝ}
    (hB : ∀ q : Event, q.1 ∈ Icc 0 S → ∀ θ ∈ P.B 0, ∀ θ' ∈ P.B 1, B q θ θ' =
      c * (∑ k, monomial e T₀ q θ θ' (J k) * T q θ fun n => e.basis q (i k n)) * A' q θ')
    (hcap : ∀ m n : ℕ, ∫⁻ q, ‖P.A 0 e 1 m (realArray e T) q‖ₑ *
      ‖P.A 1 e 1 n (fun q θ => single (A' q θ)) q‖ₑ ∂μ ≤
        ENNReal.ofReal (P.D m * P.D n * P.E * L)) :
    RowPairing P μ B (transferConstant κ T₀ (slotSum c J i) *
      (P.spectral.Λ ^ (-2:ℤ) * P.gap ^ T₀.power * (P.E * L))) := by
  obtain ⟨M₀,h₀⟩ := tensor_bounded hT
  obtain ⟨M₁,h₁⟩ := cylinder_bounded hA'
  have h1 : ‖single 1‖ₑ = 1 := by rw [single_enorm,enorm_one]
  have h₂ (q : Event) (hq : q.1 ∈ Icc 0 S) (θ : Sphere) :
      ‖single (A' q θ)‖ₑ ≤ P.ball.indicator (fun _ => (M₁ : ℝ≥0∞)) q.2 :=
    (single_enorm _).trans_le (h₁ q hq θ)
  have h₃ (q : Event) (_ : q.1 ∈ Icc 0 S) (_ : q.2 ∈ P.ball) :
      ‖single 1‖ₑ ≤ ((1 : ℝ≥0) : ℝ≥0∞) := h1.trans_le ENNReal.coe_one.ge
  have hY : JointBorel S fun q θ => single (A' q θ) :=
    single_continuous.measurable.comp (joint_borel hA'.joint)
  have hO : Measurable ((Icc (0:ℝ) S ×ˢ (univ : Set Space)).restrict fun _ : Event => single 1) :=
    measurable_const
  have hv (q : Event) (hq : q.1 ∈ Icc 0 S) (θ : Sphere) (hθ : θ ∈ P.B 0) (θ' : Sphere)
      (hθ' : θ' ∈ P.B 1) : (B q θ θ' : ℂ) = (slotSum c J i).value (monomial e T₀ q θ θ')
        (realArray e T q θ) (single (A' q θ')) (single 1) := by
    rw [slotSum_value c J i _ _ (fun I => T q θ fun n => e.basis q (I n)) fun I => rfl,
      hB q hq θ hθ θ' hθ']
  have hb (q : Event) (hq : q.1 ∈ Icc 0 S) (θ : Sphere) (_ : θ ∈ P.B 0) (θ' : Sphere)
      (_ : θ' ∈ P.B 1) : ‖realArray e T q θ‖ₑ * ‖single (A' q θ')‖ₑ * ‖single 1‖ₑ ≤
        P.ball.indicator (fun _ => ((M₀ * M₁ * 1 : ℝ≥0) : ℝ≥0∞)) q.2 :=
    P.product_bounded (O := fun _ => single 1) (h₀ e) h₂ h₃ hq θ θ'
  have hc (m n : ℕ) : ∫⁻ q, ‖P.A 0 e 1 m (realArray e T) q‖ₑ *
      ‖P.A 1 e 1 n (fun q θ => single (A' q θ)) q‖ₑ * ‖single 1‖ₑ ∂μ ≤
        ENNReal.ofReal (P.D m * P.D n * P.E * L) := by
    simp only [h1,mul_one]
    exact hcap m n
  exact measure_contraction P hμ e T₀ (slotSum c J i) hv (realArray_borel e hT) hY hO
    (fun _ _ _ => Complex.ofReal_im _) hb hL hc

/-- The constant of the row `⟨∇A,W⟩A'/h`. -/
def slopeConstant (κ : GeometryConstants) : ℝ :=
  transferConstant κ (⟨[],[],![.W],0,1⟩ : NormalMonomial 1)
    (slotSum 1 (fun I : Fin 1 → Fin 3 => I) fun I => I)

/-- The row `⟨∇A,W⟩A'/h` of inverse degree two. -/
theorem slope_row (hA : CylinderScalar P A)
    (hcap : ∀ m n : ℕ, ∫⁻ q, ‖P.A 0 e 1 m (realArray e (slopeTensor G A)) q‖ₑ *
      ‖P.A 1 e 1 n (fun q θ => single (A' q θ)) q‖ₑ ∂μ ≤
        ENNReal.ofReal (P.D m * P.D n * P.E * L)) :
    RowPairing P μ (fun q θ θ' => diff (E := Space) (Time.Domain.closedInterval G.pos)
        (fun p => A p θ) q ((0:ℝ),sumN G.phase q θ θ') / sinSq G.phase q θ θ' * A' q θ')
      (slopeConstant κ * (P.spectral.Λ ^ (-2:ℤ) * P.gap ^ (-2:ℤ) * (P.E * L))) := by
  refine array_row P hμ e hA' hL (⟨[],[],![.W],0,1⟩ : NormalMonomial 1) 1
    (fun I : Fin 1 → Fin 3 => I) (fun I => I) (slope_cylinder hA) (fun q hq θ _ θ' _ => ?_) hcap
  rw [monomial_contract e _ (slopeTensor G A q θ) q θ θ']
  change _ / (1 - G.slab.slice q (G.N q θ) (G.N q θ') ^ 2) * _ = 1 * (1 * 1 /
    ((G.slab.slice q (G.N q θ) (G.N q θ') - 1) ^ 0 *
      (1 - G.slab.slice q (G.N q θ) (G.N q θ') ^ 2) ^ 1) *
        diff (E := Space) (Time.Domain.closedInterval G.pos) (fun p => A p θ) q
          ((0:ℝ),G.N q θ + G.N q θ')) * A' q θ'
  rw [pow_zero,pow_one,one_mul,one_mul,one_mul,one_div,div_eq_inv_mul]
  rfl

/-- The normal monomials of `tr Θ/h`, `sΘ(V,V)/h²` and `s(1+s)α·V/h²`. -/
def traceMonomial : NormalMonomial 0 := ⟨[],[],![],0,1⟩

@[inherit_doc traceMonomial]
def shearMonomial : NormalMonomial 2 := ⟨[.s],[],![.V,.V],0,2⟩

@[inherit_doc traceMonomial]
def turnMonomial : NormalMonomial 1 := ⟨[.s,.oneAdd],[],![.V],0,2⟩

/-- The constant of the row `ATA'`. -/
def rateConstant (κ : GeometryConstants) : ℝ :=
  2 * transferConstant κ traceMonomial (slotSum 1 (fun _ : Fin 3 => default) fun k _ => k :
      Contraction 0 (Fin 2 → Fin 3) (Fin 0 → Fin 3) (Fin 0 → Fin 3)) +
    2 * transferConstant κ shearMonomial (slotSum 2 (fun I : Fin 2 → Fin 3 => I) fun I => I) +
      transferConstant κ turnMonomial (slotSum 2 (fun I : Fin 1 → Fin 3 => I) fun I => I)

/-- The row `ATA'` with `T = tr Θ/h + 2sΘ(V,V)/h² + 2s(1+s)α·V/h²`. The inverse degrees of the three
parts are two, two and three. -/
theorem rate_row (hA : CylinderScalar P A)
    (hs : ∀ m n : ℕ, ∫⁻ q, ‖P.A 0 e 1 m (realArray e (shearTensor G A)) q‖ₑ *
      ‖P.A 1 e 1 n (fun q θ => single (A' q θ)) q‖ₑ ∂μ ≤
        ENNReal.ofReal (P.D m * P.D n * P.E * L))
    (ht : ∀ m n : ℕ, ∫⁻ q, ‖P.A 0 e 1 m (realArray e (turnTensor G A)) q‖ₑ *
      ‖P.A 1 e 1 n (fun q θ => single (A' q θ)) q‖ₑ ∂μ ≤
        ENNReal.ofReal (P.D m * P.D n * P.E * L)) :
    RowPairing P μ (fun q θ θ' => A q θ * currentRate G.phase q θ θ' * A' q θ')
      (rateConstant κ * (P.spectral.Λ ^ (-2:ℤ) * P.gap ^ (-3:ℤ) * (P.E * L))) := by
  have r₁ := array_row P hμ e hA' hL traceMonomial 1 (fun _ : Fin 3 => default) (fun k _ => k)
    (shear_cylinder hA) (B := fun q θ θ' => A q θ *
      (formTrace G.slab q (Theta G.phase q θ) / sinSq G.phase q θ θ') * A' q θ')
    (fun q hq θ _ θ' _ => by
      have hm (J : Fin 0 → Fin 3) :
          monomial e traceMonomial q θ θ' J = (sinSq G.phase q θ θ')⁻¹ := by
        rw [monomial,NormalMonomial.value]
        simp only [traceMonomial,List.map_nil,List.prod_nil,Finset.univ_eq_empty,
          Finset.prod_empty,pow_zero,pow_one,one_mul,one_div]
        rfl
      simp only [hm,shearTensor_apply]
      rw [frame_trace e hq,← Finset.mul_sum,← Finset.mul_sum]
      ring) hs
  have r₂ := array_row P hμ e hA' hL shearMonomial 2 (fun I : Fin 2 → Fin 3 => I) (fun I => I)
    (shear_cylinder hA) (B := fun q θ θ' => A q θ *
      (2 * Canonical.s G.phase q θ θ' * Theta G.phase q θ (Canonical.V G.phase q θ θ')
        (Canonical.V G.phase q θ θ') / sinSq G.phase q θ θ' ^ 2) * A' q θ')
    (fun q hq θ _ θ' _ => by
      rw [monomial_contract e shearMonomial (shearTensor G A q θ) q θ θ']
      change _ = 2 * (Canonical.s G.phase q θ θ' * 1 * 1 /
        ((Canonical.s G.phase q θ θ' - 1) ^ 0 * sinSq G.phase q θ θ' ^ 2) *
          (A q θ * Theta G.phase q θ (Canonical.V G.phase q θ θ')
            (Canonical.V G.phase q θ θ'))) * A' q θ'
      rw [pow_zero]
      ring) hs
  have r₃ := array_row P hμ e hA' hL turnMonomial 2 (fun I : Fin 1 → Fin 3 => I) (fun I => I)
    (turn_cylinder hA) (B := fun q θ θ' => A q θ *
      (2 * Canonical.s G.phase q θ θ' * (1 + Canonical.s G.phase q θ θ') *
        G.slab.slice q (alpha G.phase q θ) (Canonical.V G.phase q θ θ') /
          sinSq G.phase q θ θ' ^ 2) * A' q θ')
    (fun q hq θ _ θ' _ => by
      rw [monomial_contract e turnMonomial (turnTensor G A q θ) q θ θ']
      change _ = 2 * (Canonical.s G.phase q θ θ' * ((1 + Canonical.s G.phase q θ θ') * 1) * 1 /
        ((Canonical.s G.phase q θ θ' - 1) ^ 0 * sinSq G.phase q θ θ' ^ 2) *
          (A q θ * G.slab.slice q (alpha G.phase q θ) (Canonical.V G.phase q θ θ'))) * A' q θ'
      rw [pow_zero]
      ring) ht
  refine (((r₁.add hμ r₂).add hμ r₃).congr hμ fun q _ θ _ θ' _ => ?_).mono ?_
  · rw [currentRate]
    ring
  · have p₁ : traceMonomial.power = -2 := rfl
    have p₂ : shearMonomial.power = -2 := rfl
    have p₃ : turnMonomial.power = -3 := rfl
    have hg : P.gap ^ (-2:ℤ) ≤ 2 * P.gap ^ (-3:ℤ) := by
      simpa using P.gap_degree (d := 3) (d' := 2) (by norm_num)
    have hR : 0 ≤ P.E * L := mul_nonneg P.E_nonneg hL
    have hΛ : 0 ≤ P.spectral.Λ ^ (-2:ℤ) := zpow_nonneg (ScalarPair.Λ_pos P.spectral).le _
    have h {c : ℝ} (hc : 0 ≤ c) : c * (P.spectral.Λ ^ (-2:ℤ) * P.gap ^ (-2:ℤ) * (P.E * L)) ≤
        2 * c * (P.spectral.Λ ^ (-2:ℤ) * P.gap ^ (-3:ℤ) * (P.E * L)) :=
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hg hΛ) hR) hc).trans_eq (by ring)
    rw [p₁,p₂,p₃,rateConstant,add_mul,add_mul]
    exact add_le_add (add_le_add (h (transferConstant_nonneg _ _ _))
      (h (transferConstant_nonneg _ _ _))) le_rfl

/-- The constant of the row `⟨∇log n,W⟩AA'/h`. -/
def lapseConstant (κ : GeometryConstants) : ℝ :=
  transferConstant κ (⟨[],[],![.W],0,1⟩ : NormalMonomial 1) outsideSum

/-- The row `⟨∇log n,W⟩AA'/h` of inverse degree two, with the outside covector `∇log n`. -/
theorem lapse_row (hA : CylinderScalar P A)
    (hcap : ∀ m n : ℕ, ∫⁻ q, ‖P.A 0 e 1 m (fun q θ => single (A q θ)) q‖ₑ *
      ‖P.A 1 e 1 n (fun q θ => single (A' q θ)) q‖ₑ * ‖G.lapseArray e q‖ₑ ∂μ ≤
        ENNReal.ofReal (P.D m * P.D n * P.E * L)) :
    RowPairing P μ (fun q θ θ' => A q θ * A' q θ' *
        diff (E := Space) (Time.Domain.closedInterval G.pos) (fun p => Real.log (G.slab.n p)) q
          ((0:ℝ),sumN G.phase q θ θ') / sinSq G.phase q θ θ')
      (lapseConstant κ * (P.spectral.Λ ^ (-2:ℤ) * P.gap ^ (-2:ℤ) * (P.E * L))) := by
  obtain ⟨M₀,h₀⟩ := cylinder_bounded hA
  obtain ⟨M₁,h₁⟩ := cylinder_bounded hA'
  obtain ⟨M₂,h₂⟩ := G.outsideSize_bounded P.ball_compact .acc
  have h₃ (q : Event) (hq : q.1 ∈ Icc 0 S) (hq' : q.2 ∈ P.ball) : ‖G.lapseArray e q‖ₑ ≤ M₂ := by
    rw [← ofReal_norm,G.lapseArray_norm e hq,← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (h₂ q hq hq')
  have hY {X : Event → Sphere → ℝ} (hX : CylinderScalar P X) :
      JointBorel S fun q θ => single (X q θ) :=
    single_continuous.measurable.comp (joint_borel hX.joint)
  have hv (q : Event) (hq : q.1 ∈ Icc 0 S) (θ : Sphere) (_ : θ ∈ P.B 0) (θ' : Sphere)
      (_ : θ' ∈ P.B 1) : ((A q θ * A' q θ' *
        diff (E := Space) (Time.Domain.closedInterval G.pos) (fun p => Real.log (G.slab.n p)) q
          ((0:ℝ),sumN G.phase q θ θ') / sinSq G.phase q θ θ' : ℝ) : ℂ) =
      outsideSum.value (monomial e (⟨[],[],![.W],0,1⟩ : NormalMonomial 1) q θ θ')
        (single (A q θ)) (single (A' q θ')) (G.lapseArray e q) := by
    have a₁ := monomial_contract e (⟨[],[],![.W],0,1⟩ : NormalMonomial 1)
      (one (G.slab.slice q (logGrad G.slab q))) q θ θ'
    have a₂ : (one (G.slab.slice q (logGrad G.slab q))) (fun _ : Fin 1 => sumN G.phase q θ θ') =
        diff (E := Space) (Time.Domain.closedInterval G.pos) (fun p => Real.log (G.slab.n p)) q
          ((0:ℝ),sumN G.phase q θ θ') := logGrad_pair (D := G.slab) hq _
    have a₃ : outsideSum.value (monomial e (⟨[],[],![.W],0,1⟩ : NormalMonomial 1) q θ θ')
        (single (A q θ)) (single (A' q θ')) (G.lapseArray e q) = ∑ I : Fin 1 → Fin 3,
          (1:ℂ) * (monomial e (⟨[],[],![.W],0,1⟩ : NormalMonomial 1) q θ θ' I : ℂ) *
            ((A q θ : ℂ) * (A' q θ' : ℂ) *
              ((one (G.slab.slice q (logGrad G.slab q)) fun i => e.basis q (I i) : ℝ) : ℂ)) := rfl
    have a₄ : A q θ * A' q θ' *
        diff (E := Space) (Time.Domain.closedInterval G.pos) (fun p => Real.log (G.slab.n p)) q
          ((0:ℝ),sumN G.phase q θ θ') / sinSq G.phase q θ θ' = A q θ * A' q θ' *
        ∑ I, monomial e (⟨[],[],![.W],0,1⟩ : NormalMonomial 1) q θ θ' I *
          one (G.slab.slice q (logGrad G.slab q)) fun i => e.basis q (I i) := by
      rw [a₁]
      change _ = A q θ * A' q θ' * (1 * 1 / ((Canonical.s G.phase q θ θ' - 1) ^ 0 *
        sinSq G.phase q θ θ' ^ 1) * (one (G.slab.slice q (logGrad G.slab q)))
          fun _ : Fin 1 => sumN G.phase q θ θ')
      rw [a₂,pow_zero]
      ring
    rw [a₃,a₄,Finset.mul_sum,Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    push_cast
    ring
  exact measure_contraction P hμ e (⟨[],[],![.W],0,1⟩ : NormalMonomial 1) outsideSum hv (hY hA)
    (hY hA') (G.lapseArray_borel e) (fun _ _ _ => Complex.ofReal_im _) (M := M₀ * M₁ * M₂)
    (fun q hq θ _ θ' _ => P.product_bounded (fun q hq θ => (single_enorm _).trans_le (h₀ q hq θ))
      (fun q hq θ => (single_enorm _).trans_le (h₁ q hq θ)) h₃ hq θ θ') hL hcap

end Rows

theorem row_constants (κ : GeometryConstants) :
    0 ≤ slopeConstant κ ∧ 0 ≤ rateConstant κ ∧ 0 ≤ lapseConstant κ :=
  ⟨transferConstant_nonneg _ _ _,add_nonneg (add_nonneg
    (mul_nonneg zero_le_two (transferConstant_nonneg _ _ _))
      (mul_nonneg zero_le_two (transferConstant_nonneg _ _ _))) (transferConstant_nonneg _ _ _),
    transferConstant_nonneg _ _ _⟩

/-! ### The opposite order -/

/-- A row for the exchanged caps is a row with the two angles exchanged. -/
theorem RowPairing.swap {P : GeometryPair κ G} {μ : Measure Event} (hμ : PairMeasure P μ)
    {B : Event → Sphere → Sphere → ℝ} {R : ℝ} (h : RowPairing P.swap μ B R) :
    RowPairing P μ (fun q θ θ' => B q θ' θ) R := by
  haveI := hμ.finite
  have hs (q : Event) (z : Space × Space) :
      conj (rowSymbol (fun q θ θ' => B q θ' θ) q z.swap) = rowSymbol B q z := by
    rw [rowSymbol,rowSymbol,Complex.conj_ofReal]
    exact congrArg (fun a : ℝ => ((B q (Initial.Differentiate.unit z.1)
      (Initial.Differentiate.unit z.2) / a : ℝ) : ℂ)) (mul_comm _ _)
  constructor
  · have hw (z : Space × Space) : pairWeight (P.η 0) (P.η 1) P.spectral.v z =
        conj (pairWeight (P.swap.η 0) (P.swap.η 1) P.swap.spectral.v z.swap) := by
      change ((P.η 0 (Initial.Differentiate.unit z.1) *
          P.η 1 (Initial.Differentiate.unit z.2) : ℝ) : ℂ) *
            (P.spectral.v z.1 * conj (P.spectral.v z.2)) =
        conj (((P.η 1 (Initial.Differentiate.unit z.2) *
          P.η 0 (Initial.Differentiate.unit z.1) : ℝ) : ℂ) *
            (P.spectral.v z.2 * conj (P.spectral.v z.1)))
      rw [map_mul,map_mul,Complex.conj_ofReal,Complex.conj_conj]
      push_cast
      ring
    have hm : MeasurePreserving (fun p : Event × (Space × Space) => (p.1,p.2.swap))
        (μ.prod volume) (μ.prod volume) :=
      (MeasurePreserving.id μ).prod Measure.measurePreserving_swap
    have h₁ := Complex.conjCLE.toContinuousLinearMap.integrable_comp
      (hm.integrable_comp_of_integrable h.1)
    refine h₁.congr (.of_forall fun p => ?_)
    change conj (pairWeight (P.swap.η 0) (P.swap.η 1) P.swap.spectral.v p.2.swap *
      rowSymbol B p.1 p.2.swap) = _
    rw [map_mul,← hw,← hs,Complex.conj_conj,Prod.swap_swap]
  · have h₂ := P.toScalarPair.pairing_swap μ (rowSymbol fun q θ θ' => B q θ' θ)
    have h₃ : (fun (q : Event) (z : Space × Space) =>
        conj (rowSymbol (fun q θ θ' => B q θ' θ) q z.swap)) = rowSymbol B :=
      funext fun q => funext fun z => hs q z
    rw [h₃] at h₂
    have h₄ := congrArg norm h₂
    rw [RCLike.norm_conj] at h₄
    exact h₄.trans_le h.2

end Curvature.Aggregation.CompactEstimates
