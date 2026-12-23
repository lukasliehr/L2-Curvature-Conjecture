import Curvature.Optical.Buffer.Angular.GlobalSymbols
import Curvature.Optical.CapProducts.Ray.Statement

/-!
# The cap estimates on the original prepared slab

Step 3 of `st:a19-angular-assembly:main`. An angular cap over the buffer of an angular prefix is a
fixed cap datum with the same phase, frame, measures and spectral classes. A class is the weighted
integral of its Borel representative with the indicator of the closed cap as weight, and the mass is
its norm. Thus the two cap theorems give the fixed-time, bulk and centre ray estimates of the
record. The ray estimates use the scalar excess test of the ray input as a hypothesis.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.CapProducts

open Aggregation.Spectral (annulus Datum angularMul)
open Angular (Space Sphere)
open Buffer Buffer.FixedData
open Initial.Differentiate (unit)

variable {q : FixedChoices} {S η : ℝ} (D : FixedData q S η) (g : D.Data)

/-! ### A class as a weighted datum -/

/-- A Borel representative of a class which is zero off the annular cap. -/
def classDatum : Space → ℂ := (D.spectral.exists_representative g).choose

theorem classDatum_spec : D.spectral.Represents g (classDatum D g) :=
  (D.spectral.exists_representative g).choose_spec

/-- The representative of a class with the indicator of the closed cap as weight. -/
def ofClass : CapDatum D where
  χ := D.cap.indicator 1
  h := classDatum D g
  borel := measurable_one.indicator D.spectral.cap_measurable
  mem θ := by
    by_cases h : θ ∈ D.cap
    · rw [indicator_of_mem h]
      exact ⟨zero_le_one,le_rfl⟩
    · rw [indicator_of_notMem h]
      exact ⟨le_rfl,zero_le_one⟩
  off θ h := indicator_of_notMem h _
  datum := by
    have h := (D.representative (classDatum_spec D g)).1
    exact ⟨h.borel,fun ξ hξ => h.off ξ fun h1 => hξ (D.mem_sector.mp h1).1,h.square⟩

/-- The weight and its root act as the identity on the representative. -/
theorem ofClass_mul (φ : ℝ → ℝ) (h1 : φ 1 = 1) :
    angularMul (fun θ => φ ((ofClass D g).χ θ)) (ofClass D g).h = classDatum D g := by
  funext ξ
  change (φ (D.cap.indicator 1 (unit ξ)) : ℂ) * classDatum D g ξ = classDatum D g ξ
  by_cases h : ξ ∈ D.sector
  · rw [indicator_of_mem (D.mem_sector.mp h).2,Pi.one_apply,h1,Complex.ofReal_one,one_mul]
  · rw [(classDatum_spec D g).off ξ h,mul_zero]

theorem ofClass_γ : (ofClass D g).γ = ‖g‖ := by
  rw [CapDatum.γ,ofClass_mul D g Real.sqrt Real.sqrt_one,(classDatum_spec D g).norm,toReal_enorm]

theorem ofClass_class : (ofClass D g).class' = g := by
  have h1 := (ofClass D g).class_represents.ae_eq
  rw [ofClass_mul D g (fun r => r) rfl] at h1
  exact Subtype.ext (Lp.ext (h1.symm.trans (classDatum_spec D g).ae_eq))

theorem ofClass_op {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    {G : ℝ × Space → Sphere → V} (hG : D.Amplitude G) {p : ℝ × Space} (hp : p ∈ region S) :
    (ofClass D g).op V G p = D.op G g p := by
  rw [((ofClass D g).op_class hG hp).2,ofClass_class]

end Curvature.Optical.CapProducts

namespace Curvature.Optical.Buffer

open Angular (Space Sphere)
open CapProducts (Symbol cutSymbol_power exponents family fixed_family ofClass ofClass_op ofClass_γ
  ray_transport region weightSymbol)
open PhaseSlab (cutWeight size size_nonneg sliceVolume slabVolume)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p₀ : Initial.Annulus.Parameters A}

namespace AngularPrefix

variable {P : AngularChoices p₀} {S h η : ℝ} (D : AngularPrefix P S h η)

/-- The fixed data of a cap over the buffer of the prefix. -/
def capData (hh : h ≤ 1/(128*129)) (j : ℕ) (ν : Sphere) {cs : ℝ}
    (hc : cs ∈ Ioc 0 P.fixedData.aperture) : FixedData P.fixedData S η where
  toFixedInput := D.fixedInput hh
  j := j
  ν := ν
  cs := cs
  cs_mem := hc

/-- The ray data of a cap over the buffer of the prefix. -/
def rayCapData (hh : h ≤ 1/(128*129)) {Cexc : ℝ} (hC : 1 ≤ Cexc)
    (he : RayExcess (P.rayData hC) (D.fixedInput hh)) (j : ℕ) (ν : Sphere) {cs : ℝ}
    (hc : cs ∈ Ioc 0 P.fixedData.aperture) : CapProducts.RayData (P.rayData hC) S η where
  toRayInput := D.rayInput hh hC he
  j := j
  ν := ν
  cs := cs
  cs_mem := hc

variable {F : CapChoices} {cs : ℝ} {j : ℕ}

/-- The cut weights and their sizes in the record are those of the fixed input. -/
theorem cap_weights (hh : h ≤ 1/(128*129)) (ν : Sphere) (hc : cs ∈ Ioc 0 P.fixedData.aperture)
    (K : AngularCap P.toPreparation F S h η P.I₀ cs j) (hK : K.toPreparedBuffer = D.buffer) (a : ℝ)
    (n : ℕ) : K.Ga a n = cutWeight (D.capData hh j ν hc).toOpticalSlab P.fixedData.ι a n ∧
      K.weight n = η * (1/64)^n := by
  obtain ⟨B,h1,h2,h3⟩ := K
  subst hK
  refine ⟨funext fun p => funext fun θ => ?_,?_⟩
  · refine Eq.trans ?_ (cutSymbol_power (D.capData hh j ν hc) a n p θ)
    exact congrArg (D.buffer.b p θ ^ a * ·)
      (CapProducts.cutSymbol_eq (D.capData hh j ν hc) n p θ).symm
  · change η / 64^n = η * (1/64)^n
    rw [one_div,inv_pow,div_eq_mul_inv]

/-- The fixed-time and bulk estimates of every angular cap over the buffer of a prefix. The base is
`B₀ = 6H`, and the constant is chosen from the preparation and the list of exponents. -/
theorem fixed_estimates (P : AngularChoices p₀) (F : CapChoices) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {S h η : ℝ} (D : AngularPrefix P S h η), h ≤ 1/(128*129) →
      ∀ {cs : ℝ} {j : ℕ} (K : AngularCap P.toPreparation F S h η P.I₀ cs j),
        K.toPreparedBuffer = D.buffer → cs ≤ P.fixedData.aperture →
          K.FixedEstimates C (6*P.fixedData.H) := by
  obtain ⟨C,hC,hb⟩ := fixed_family P.fixedData F.powers
  refine ⟨C,hC,fun {S h η} D hh {cs j} K hK hc => ?_⟩
  have hw := fun ν (hc : cs ∈ Ioc 0 P.fixedData.aperture) => D.cap_weights hh ν hc K hK
  obtain ⟨B,h1,h2,h3⟩ := K
  subst hK
  refine ⟨zero_lt_one.trans_le hC,by linarith [P.fixedData.one_le_H],fun ν f => ?_⟩
  have hc' : cs ∈ Ioc 0 P.fixedData.aperture := ⟨h3.1,hc⟩
  have H := hb (D.capData hh j ν hc') f
  have hp (G : ℝ × Space → Sphere → ℝ) (E : ℝ) (h : Symbol (D.capData hh j ν hc') F.powers G E) :
      AngularCap.PowerBound (F := F) (cs := cs) (j := j) ⟨D.buffer,h1,h2,h3⟩ C (6*P.fixedData.H) ν
        (AngularCap.family (F := F) (cs := cs) (j := j) ⟨D.buffer,h1,h2,h3⟩ ν f) ‖f‖ G E :=
    fun k t ht => (H.power G E h) k t ht
  refine ⟨H.bulk,(iSup₂_mono fun t ht => ?_).trans H.slices,?_,hp _ _ .lapse,fun a ha n => ?_⟩
  · rw [add_comm]
    exact add_le_add (MeasureTheory.eLpNorm_ofReal _
      (.of_forall fun x => size_nonneg _ _)).symm.le le_rfl
  · exact hp _ _ .one
  · rw [(hw ν hc' a n).1,(hw ν hc' a n).2]
    exact hp _ _ (.weight ha n)

/-- The estimates on the centre rays of every angular cap over the buffer of a prefix, for every
number `C_exc` with the scalar excess test. -/
theorem ray_estimates (P : AngularChoices p₀) (F : CapChoices) {Cexc : ℝ} (hC : 1 ≤ Cexc) :
    ∃ C C₁ Kr : ℝ, 1 ≤ C ∧ 1 ≤ C₁ ∧ 1 ≤ Kr ∧
      ∀ {S h η : ℝ} (D : AngularPrefix P S h η) (hh : h ≤ 1/(128*129)), η ≤ 1/64 →
        RayExcess (P.rayData hC) (D.fixedInput hh) →
          ∀ {cs : ℝ} {j : ℕ} (K : AngularCap P.toPreparation F S h η P.I₀ cs j),
            K.toPreparedBuffer = D.buffer → cs ≤ P.fixedData.aperture →
              K.RayEstimates C C₁ Kr := by
  obtain ⟨C,C₁,Kr,h0,h1,h2,hb⟩ := ray_transport (P.rayData hC) F.powers
  refine ⟨C,C₁,Kr,h0,h1,h2,fun {S h η} D hh hη he {cs j} K hK hc => ?_⟩
  have hw := fun ν (hc : cs ∈ Ioc 0 P.fixedData.aperture) => D.cap_weights hh ν hc K hK
  refine ⟨zero_lt_one.trans_le h0,h1,h2,fun ν f a ha n k => ?_⟩
  have hc' : cs ∈ Ioc 0 P.fixedData.aperture := ⟨K.cs_mem.1,hc⟩
  obtain ⟨B,k1,k2,k3⟩ := K
  subst hK
  let R := D.rayCapData hh hC he j ν hc'
  have H := (hb R (ofClass R.toFixedData f) hη).1 a (Finset.mem_insert_of_mem ha) n k
  rw [ofClass_γ] at H
  have g1 : ∀ p ∈ region S, (ofClass R.toFixedData f).op _ (R.tensor k fun _ _ => 1) p =
      R.op (R.tensor k fun _ _ => ((1:ℝ):ℂ)) f p := fun p hp => by
    have h := (Symbol.one (D := R.toFixedData) (F := F.powers)).tensor_amplitude k
    rw [← ofClass_op R.toFixedData f h hp,Complex.ofReal_one]
  have g2 : ∀ p ∈ region S, (ofClass R.toFixedData f).op _ (R.tensor k fun p θ =>
      ((weightSymbol R.toFixedData a n p θ : ℝ) : ℂ)) p = R.op (R.tensor k fun p θ =>
        ((cutWeight R.toFixedData.toOpticalSlab P.fixedData.ι a n p θ : ℝ) : ℂ)) f p :=
    fun p hp => by
      have h := (Symbol.weight (D := R.toFixedData) (F := F.powers) ha n).tensor_amplitude k
      have h3 : weightSymbol R.toFixedData a n =
          cutWeight R.toFixedData.toOpticalSlab P.fixedData.ι a n :=
        funext fun p => funext fun θ => cutSymbol_power R.toFixedData a n p θ
      rw [h3]
      exact ofClass_op R.toFixedData f h hp
  have e1 := R.toBufferSlab.rayMixed_congr (ν := ν)
    (fun p hp => congrArg enorm (g1 p ⟨hp,mem_univ _⟩)) 2 ⊤
  have e2 := R.toBufferSlab.rayMixed_congr (ν := ν)
    (fun p hp => congrArg enorm (g2 p ⟨hp,mem_univ _⟩)) 2 ⊤
  rw [(hw ν hc' a n).1,(hw ν hc' a n).2]
  exact (congrArg₂ (· + ·) e1.symm
    (congrArg (ENNReal.ofReal (η*(1/64)^n)⁻¹ * ·) e2.symm)).trans_le H

end AngularPrefix
end Curvature.Optical.Buffer
