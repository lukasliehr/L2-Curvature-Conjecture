import Curvature.Extension.DatumNorms.Sizes
import Curvature.LowReference.Development.Basic
import Curvature.NormalRecord.Buffer

/-!
# Signed data

Definition `st:fd180-6:datum`. The numbers `d_buf`, `C_buf`, `C_prep`, `C₀`, M, `d_*` and `η₀` are
fixed in this order. A signed datum consists of a size `0 < η ≤ η₀`, a sign and a reference datum
`(g_o,k_o)` with `d_b ≤ c_u η`. The products belong to the global signed input `(g_o,qk_o)` on `ℝ³`.
The extension reproduces this pair, so the normalized cap is `(g_o(4x),4qk_o(4x))`.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.LowReference.Selected

open Angular (Sphere)
open Extension.Classical (ReferenceData Setup matrixField)
open Extension.DatumNorms (bufferSize datumSize)
open Harmonic (X)
open Initial.Annulus (Input Parameters contractions)
open Strategy (Sign)
open Terminal (InputChoices PreparedInput)

/-- The numbers of `st:fd180-6:datum` in their order: `d_buf > 0`, `C_buf ≥ 1`,
`C_prep ≥ max(2,2C_buf)`, `C₀ ≥ max(16,C_prep)`, `M ≥ 1`, `d_* > 0` and `0 < η₀ ≤ 1`. -/
structure SignedNumbers where
  buffer : BufferNumbers
  Cprep : ℝ
  C₀ : ℝ
  M : ℝ
  d : ℝ
  η₀ : ℝ
  prep : max 2 (2 * buffer.Cbuf) ≤ Cprep
  base : max 16 Cprep ≤ C₀
  one_le : 1 ≤ M
  pos : 0 < d
  range : η₀ ∈ Ioc (0:ℝ) 1

namespace SignedNumbers

variable (q : SignedNumbers)

/-- `c_u = 1/(C_prep C₀ M)`. -/
def cu : ℝ := 1 / (q.Cprep * q.C₀ * q.M)

theorem Cprep_le : 2 ≤ q.Cprep ∧ 2 * q.buffer.Cbuf ≤ q.Cprep :=
  ⟨(le_max_left _ _).trans q.prep,(le_max_right _ _).trans q.prep⟩

theorem C₀_le : 16 ≤ q.C₀ ∧ q.Cprep ≤ q.C₀ :=
  ⟨(le_max_left _ _).trans q.base,(le_max_right _ _).trans q.base⟩

theorem positive : 0 < q.Cprep ∧ 0 < q.C₀ ∧ 0 < q.M ∧ 0 < q.cu := by
  have h₁ : 0 < q.Cprep := two_pos.trans_le q.Cprep_le.1
  have h₂ : 0 < q.C₀ := (by norm_num : (0:ℝ) < 16).trans_le q.C₀_le.1
  have h₃ : 0 < q.M := one_pos.trans_le q.one_le
  exact ⟨h₁,h₂,h₃,one_div_pos.mpr (mul_pos (mul_pos h₁ h₂) h₃)⟩

end SignedNumbers

variable {c : Extension.Classical.Choices} {A : Setup c}

section Global

variable (Z : ReferenceData A)

/-- The joined pair `(g_o,k_o)` of a reference datum as an input on `O = ℝ³`. -/
def globalInput : Input where
  domain := ⊤
  contains := subset_univ _
  g := Z.g
  k := Z.k
  metric := Z.fields.g_smooth.contDiffOn
  second := Z.fields.k_smooth.contDiffOn
  positive := Z.fields.positive
  maximal x hx := (contractions (Extension.Classical.Cartesian.patch Z.fields.g_smooth
    Z.fields.k_smooth Z.fields.elliptic) hx).1.trans (Z.fields.trace_zero x)
  momentum x hx j := (Initial.Annulus.div (Extension.Classical.Cartesian.patch Z.fields.g_smooth
    Z.fields.k_smooth Z.fields.elliptic) hx j).trans
      (congrArg (fun v : X => v j) (Z.fields.equations x).2)
  hamiltonian x hx := (Initial.Annulus.scalar (Extension.Classical.Cartesian.patch
    Z.fields.g_smooth Z.fields.k_smooth Z.fields.elliptic) hx).trans
      ((Z.fields.equations x).1.trans (contractions (Extension.Classical.Cartesian.patch
        Z.fields.g_smooth Z.fields.k_smooth Z.fields.elliptic) hx).2.symm)

/-- The global signed input `(g_o,qk_o)` on `O = ℝ³`. -/
def signedInput (s : Sign) : Input :=
  if s.val = 1 then globalInput Z else (globalInput Z).reversed

theorem signedInput_fields (s : Sign) : (signedInput Z s).domain = ⊤ ∧
    (signedInput Z s).g = Z.g ∧ (signedInput Z s).k = s.val • Z.k := by
  rcases s.property with h | h
  · have he : signedInput Z s = (globalInput Z).reversed := if_neg (by rw [h]; norm_num)
    rw [he,h]
    exact ⟨rfl,rfl,(neg_one_smul ℝ Z.k).symm⟩
  · have he : signedInput Z s = globalInput Z := if_pos h
    rw [he,h]
    exact ⟨rfl,rfl,(one_smul ℝ Z.k).symm⟩

/-- The size of the signed input is the size of the input of the reference datum, because the
joined pair agrees with it on the closed unit ball. It is less than `δ_*`. -/
theorem signedInput_size (s : Sign) : (signedInput Z s).η = Z.input.δ ∧
    (signedInput Z s).η < ENNReal.ofReal A.δ_star := by
  have h₁ : (globalInput Z).η = Z.input.δ := (globalInput Z).eta_eq.trans
    (Extension.Classical.Boundary.size_of_closed (d' := (globalInput Z).data) Z.agreement.1
      Z.agreement.2 0)
  have h₂ : (signedInput Z s).η = Z.input.δ := by
    rcases s.property with h | h
    · have he : signedInput Z s = (globalInput Z).reversed := if_neg (by rw [h]; norm_num)
      rw [he,(globalInput Z).eta_reversed,h₁]
    · have he : signedInput Z s = globalInput Z := if_pos h
      rw [he,h₁]
  exact ⟨h₂,h₂.trans_lt Z.strict⟩

/-- The extension of the signed input is the signed joined pair itself. -/
theorem signedInput_fields_unique (s : Sign)
    (w : Extension.Classical.Boundary.Fields c (signedInput Z s).data A.s) :
    w.g = Z.g ∧ w.k = s.val • Z.k := by
  obtain ⟨d',-,-,-,-,w',-,-,h₁,h₂,h₃,-,w'',hg,hk⟩ :=
    Z.conclusion.1.2.1 s.val (s.property.symm)
  have he : (signedInput Z s).data = w'.globalData := by
    obtain ⟨e₁,e₂,e₃⟩ := signedInput_fields Z s
    have e₁' : (signedInput Z s).data.domain = w'.globalData.domain := e₁.trans h₁.symm
    have e₂' : (signedInput Z s).data.g = w'.globalData.g := e₂.trans h₂.symm
    have e₃' : (signedInput Z s).data.k = w'.globalData.k := e₃.trans h₃.symm
    generalize (signedInput Z s).data = d₁ at e₁' e₂' e₃'
    generalize w'.globalData = d₂ at e₁' e₂' e₃'
    cases d₁
    cases d₂
    cases e₁'
    cases e₂'
    cases e₃'
    rfl
  generalize (signedInput Z s).data = e at he w
  subst he
  obtain rfl : w = w'' := Subsingleton.elim _ _
  exact ⟨hg,hk⟩

end Global

/-- **Definition** `st:fd180-6:datum`, first part. A signed datum: the size `0 < η ≤ η₀`, the sign
`q = ±1` and a reference datum `(g_o,k_o)`, which contains its admissible input of size less than
`δ_*` and the estimates of the extension theorem, with `d_b = M_{0,b} ≤ c_u η`. -/
structure SignedDatum (A : Setup c) (q : SignedNumbers) where
  η : ℝ
  range : η ∈ Ioc (0:ℝ) q.η₀
  sign : Sign
  datum : ReferenceData A
  size : datumSize bufferSize (matrixField datum.g) (matrixField datum.k) 0 ≤
    ENNReal.ofReal (q.cu * η)

namespace SignedDatum

variable {q : SignedNumbers} (Y : SignedDatum A q)

/-- The buffer size `d_b = M_{0,b}` of the joined pair. -/
def db : ℝ := (datumSize bufferSize (matrixField Y.datum.g) (matrixField Y.datum.k) 0).toReal

/-- `ε = η/(C₀M)`. -/
def ε : ℝ := Y.η / (q.C₀ * q.M)

/-- `m = Mε`. -/
def m : ℝ := q.M * Y.ε

/-- `β = Mm`. -/
def β : ℝ := q.M * Y.m

/-- The Cartesian ball size `ε_in` of the signed input, with a square sum in each Sobolev norm. -/
def εin : ℝ := (signedInput Y.datum Y.sign).η.toReal

theorem ofReal_db : ENNReal.ofReal Y.db =
    datumSize bufferSize (matrixField Y.datum.g) (matrixField Y.datum.k) 0 :=
  ENNReal.ofReal_toReal (Y.size.trans_lt ENNReal.ofReal_lt_top).ne

/-- The scales: `2d_b ≤ C_prep d_b ≤ C_prep c_u η = ε` and `0 < ε ≤ 1`, `β = M²ε`, `η = C₀m`. -/
theorem scales : 0 ≤ Y.db ∧ Y.db ≤ q.cu * Y.η ∧ 2 * Y.db ≤ q.Cprep * Y.db ∧
    q.Cprep * Y.db ≤ q.Cprep * (q.cu * Y.η) ∧ q.Cprep * (q.cu * Y.η) = Y.ε ∧
    Y.ε ∈ Ioc (0:ℝ) 1 ∧ Y.β = q.M ^ 2 * Y.ε ∧ Y.η = q.C₀ * Y.m := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := q.positive
  have h₀ : 0 ≤ Y.db := ENNReal.toReal_nonneg
  have h₅ : Y.db ≤ q.cu * Y.η :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top Y.size).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg h₄.le Y.range.1.le))
  have h₆ : 1 ≤ q.C₀ * q.M :=
    one_le_mul_of_one_le_of_one_le (le_trans (by norm_num) q.C₀_le.1) q.one_le
  refine ⟨h₀,h₅,mul_le_mul_of_nonneg_right q.Cprep_le.1 h₀,mul_le_mul_of_nonneg_left h₅ h₁.le,?_,
    ⟨div_pos Y.range.1 (mul_pos h₂ h₃),?_⟩,?_,?_⟩
  · rw [SignedNumbers.cu,ε]
    field_simp
  · exact (div_le_self Y.range.1.le h₆).trans (Y.range.2.trans q.range.2)
  · rw [β,m]
    ring
  · rw [m,ε]
    field_simp

/-- The ball size: `ε_in < δ_*` and `ε_in ≤ 2d_b`. In particular it vanishes with `d_b`. -/
theorem ball_size : 0 ≤ Y.εin ∧ Y.εin < A.δ_star ∧ Y.εin ≤ 2 * Y.db := by
  obtain ⟨h₁,h₂⟩ := signedInput_size Y.datum Y.sign
  refine ⟨ENNReal.toReal_nonneg,?_,?_⟩
  · exact (ENNReal.toReal_lt_toReal (h₂.trans ENNReal.ofReal_lt_top).ne
      ENNReal.ofReal_ne_top).mpr h₂ |>.trans_eq (ENNReal.toReal_ofReal A.δ_star_range.1.le)
  · have h₃ : (signedInput Y.datum Y.sign).η ≤ ENNReal.ofReal (2 * Y.db) := by
      rw [h₁,ENNReal.ofReal_mul zero_le_two,Y.ofReal_db,← NormalRecord.referenceSize_buffer,
        Strategy.NormalGraph.referenceSize_eq,ENNReal.ofReal_ofNat]
      exact Y.datum.input_le
    exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg zero_le_two Y.scales.1) h₃

/-- The normalized metric `g_o(4x)`. -/
def capMetric (x : X) : Extension.Classical.Matrix3 := matrixField Y.datum.g ((4:ℝ) • x)

/-- The normalized second form `4qk_o(4x)`. -/
def capSecond (x : X) : Extension.Classical.Matrix3 :=
  (4 * Y.sign.val) • matrixField Y.datum.k ((4:ℝ) • x)

/-- `d_ph = M_{0,b}`, computed on the normalized cap in x. -/
def dph : ℝ := (datumSize bufferSize Y.capMetric Y.capSecond 0).toReal

variable {p : Parameters A}

/-- The size condition of the common preparation for the signed input. -/
def Prepared (P : InputChoices p) : Prop :=
  (signedInput Y.datum Y.sign).η ≤ ENNReal.ofReal P.εprep

theorem prepared_iff (P : InputChoices p) : Y.Prepared P ↔ Y.εin ≤ P.εprep := by
  have h := ((signedInput_size Y.datum Y.sign).2.trans ENNReal.ofReal_lt_top).ne
  exact (ENNReal.le_ofReal_iff_toReal_le h P.εprep_pos.le)

variable {P : InputChoices p} (h : Y.Prepared P)

/-- The signed input `(g_o,qk_o)` on `ℝ³` with the common preparation. -/
def prepared : PreparedInput P := .ofInput (signedInput Y.datum Y.sign) h

/-- The joined pair of the signed input is `(g_o,qk_o)`, its normalized cap is
`(g_o(4x),4qk_o(4x))`, its size `d` is `d_ph` and its ball size is `ε_in`. -/
theorem prepared_pair :
    ((Y.prepared h).joinedMetric = matrixField Y.datum.g ∧
      (Y.prepared h).joinedSecond = Y.sign.val • matrixField Y.datum.k) ∧
    ((Y.prepared h).g₀ = Y.capMetric ∧ (Y.prepared h).k₀ = Y.capSecond) ∧
    (Y.prepared h).d = Y.dph ∧ (Y.prepared h).ε = Y.εin := by
  obtain ⟨hg,hk⟩ := signedInput_fields_unique Y.datum Y.sign (Y.prepared h).input.w
  have h₁ : (Y.prepared h).joinedMetric = matrixField Y.datum.g := congrArg matrixField hg
  have h₂ : (Y.prepared h).joinedSecond = Y.sign.val • matrixField Y.datum.k := by
    refine (congrArg matrixField hk).trans (funext fun x => ?_)
    rfl
  have h₃ : (Y.prepared h).g₀ = Y.capMetric := funext fun x =>
    ((Y.prepared h).pairs x).1.trans (congrFun h₁ _)
  have h₄ : (Y.prepared h).k₀ = Y.capSecond := funext fun x => by
    rw [((Y.prepared h).pairs x).2.1,h₂,capSecond,Pi.smul_apply,mul_smul]
  refine ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩,?_,rfl⟩
  rw [PreparedInput.d,PreparedInput.weightedSize_eq,h₃,h₄,dph]

/-- The initial values of the phases for the signed input, `p_-(x,ω) = U(x,ω)` and
`u_in(x,ω) = p_+(x,ω) = -U(x,-ω)`. For `d_b = 0` the seed is affine, and ε is still positive. -/
theorem prepared_seed :
    (∀ x θ, (Y.prepared h).phase Optical.NormalData.minus (x,θ) = (Y.prepared h).U (x,θ) ∧
      (Y.prepared h).phase Optical.NormalData.plus (x,θ) = -(Y.prepared h).U (x,-θ)) ∧
    (Y.db = 0 → (∀ x θ, (Y.prepared h).U (x,θ) = inner ℝ x θ.val) ∧ 0 < Y.ε) := by
  refine ⟨fun x θ => ⟨(Y.prepared h).phase_minus x θ,(Y.prepared h).phase_plus x θ⟩,fun h₀ => ?_⟩
  have h₁ : Y.εin = 0 := le_antisymm (Y.ball_size.2.2.trans_eq (by rw [h₀,mul_zero])) Y.ball_size.1
  exact ⟨((Y.prepared h).U_zero h₁).1,Y.scales.2.2.2.2.2.1.1⟩

end SignedDatum

end Curvature.LowReference.Selected
