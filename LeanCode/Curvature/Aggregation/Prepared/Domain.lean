import Curvature.Aggregation.AngularProducts.Field
import Curvature.Aggregation.PreparedPair.Datum
import Curvature.Aggregation.PrefixData.Individual
import Curvature.Aggregation.Prepared.Faces
import Curvature.Aggregation.Prepared.SectorFields

/-!
# The domain of the prepared prefixes

Definition `st:p1-pullback:domain`. The common choices are completed by the constants of the ordered
products, which also precede the prefix and agree with the numbers of the other fields. A signed
prefix of size `0 < η ≤ η₀` is prepared if the fields (1)-(4) hold for the same objects. The split
`X^o, Y^o` in field (4) and the adapted frame of the connection estimates belong to the datum of
field (1). The uniform domain consists of all prepared prefixes, for both signs and both branches,
with all `p,j,Ω,h₀`. The domain of one signed datum is the subset with its extension and its sign.
-/

open MeasureTheory Set
open scoped ContDiff ENNReal
noncomputable section
set_option synthInstance.maxSize 3072

namespace Curvature.Aggregation

open Angular (Space Sphere)
open CapInputs (SingleConstants)
open Initial.Annulus (CutoffInput Parameters)
open Optical.AngularGeometry (untwo untwo_two)
open Optical.Buffer (AssemblyChoices SliceFrame aperture)
open Optical.NormalData (Event Sign)
open PrefixData (normalTurnLength screenTurnLength slots)
open Strategy.Provisional (Preparation)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}

/-! ### The constants -/

/-- The choices of `st:angular:choices` with the constants of field (4). The latter contain the
constants of the individual caps, `K_b`, `C_sec` and the constants `K, K_sh, A₀, C₀` of the
transport records. The numbers `K_f`, `K_ch`, `A`, `K₁`, the affine radius, the bound of the label
interval and `r_*` are the ones of the other fields. -/
structure PreparedChoices (p : Parameters A) extends OpticalChoices p where
  products : ProductConstants
  section_eq : products.Kf = Kf
  affine_eq : products.Raff = Raff
  chord_eq : products.K = Kch
  base_eq : products.A = base
  bound_eq : products.K₁ = K₁
  length_eq : products.ℓ = labelLength
  separation_eq : products.r₀ = caps.r

variable {p : Parameters A}

/-- The choices exist in the prescribed order. The numbers of `OpticalChoices.exists_choices`, the
constants of the individual caps and the bounds of the products are arbitrary in their ranges. Then
`K_ch` is any number above `K_f` and the individual chord constant, and `A` is any number above
`K_ch` and all bases. After them all sufficiently small apertures are admissible. -/
theorem PreparedChoices.exists_choices (P : Preparation p) (E : AssemblyChoices p)
    (hs : E.seed = P.seed) {K R₀ Raff Ke ℓ Kf K₁ ηc ηb r : ℝ} (hK : 1 ≤ K) (h₀ : 1 ≤ R₀)
    (hR : 4 * R₀ < E.R) (ha : 1 ≤ Raff) (he : 1 ≤ Ke) (hℓ : 0 < ℓ) (T : AngularTests)
    (hT : T.powers = lapseList) (hc : T.c ≤ aperture E.toPreparation E.I₀) (hηc : 0 < ηc)
    (hηb : 0 < ηb) (hf : 1 ≤ Kf) (h₁ : Kf ≤ K₁) (hr : 1 ≤ r) (s : SingleConstants)
    {Kb Cw Ktr Ksh A₀ C₀ Csec : ℝ} (hb : 1 ≤ Kb) (hw : 1 ≤ Cw) (ht : 1 ≤ Ktr) (hsh : 1 ≤ Ksh)
    (hA₀ : 1 ≤ A₀) (hC₀ : 1 ≤ C₀) (hsec : 1 ≤ Csec) :
    ∀ Kch, max Kf s.K ≤ Kch → ∀ B, max Kch (max s.A (max Ktr A₀)) ≤ B →
      ∃ c₂ ∈ Ioc (0:ℝ) (1/8), c₂ ≤ T.c ∧
        ∀ κ : CapConstants, κ.r = r → κ.d₀ ≤ T.dIn → κ.c ≤ c₂ → ∃ C : PreparedChoices p,
          (C.preparation = P ∧ C.K = K ∧ C.R₀ = R₀ ∧ C.caps = κ) ∧
          (C.assembly = E ∧ C.Raff = Raff ∧ C.Ke = Ke ∧ C.labelLength = ℓ ∧ C.tests = T) ∧
          (C.ηcap = ηc ∧ C.ηbroad = ηb ∧ C.Kf = Kf ∧ C.Kch = Kch ∧ C.base = B ∧ C.K₁ = K₁) ∧
          (C.products.single = s ∧ C.products.Kb = Kb ∧ C.products.C = Cw) ∧
          (C.products.Ktr = Ktr ∧ C.products.Ksh = Ksh ∧ C.products.A₀ = A₀ ∧
            C.products.C₀ = C₀) ∧ C.products.Csec = Csec := by
  intro Kch hch B hB
  obtain ⟨c₂,h2,h3,h4⟩ := OpticalChoices.exists_choices P E hs hK h₀ hR ha he hℓ T hT hc hηc hηb hf
    ((le_max_left _ _).trans hch) ((le_max_left _ _).trans hB) h₁ hr
  refine ⟨c₂,h2,h3,fun κ hκ hd hle => ?_⟩
  obtain ⟨C,e₁,e₂,e₃,e₄,e₅,e₆,e₇,e₈⟩ := h4 κ hκ hd hle
  obtain ⟨m,⟨f₁,f₂,f₃,f₄,f₅,f₆⟩,⟨g₁,g₂,g₃,g₄,g₅,g₆,g₇⟩,i₁,i₂,-⟩ :=
    ProductConstants.exists_constants s (ℓ := ℓ) (hf.trans h₁) hb hw hr hf ha ht hsh hA₀ hC₀ hsec
      Kch hch B hB
  exact ⟨{ C with
    products := m
    section_eq := g₁.trans e₅.symm
    affine_eq := g₂.trans e₂.2.1.symm
    chord_eq := i₁.trans e₆.symm
    base_eq := i₂.trans e₇.symm
    bound_eq := f₃.trans e₈.symm
    length_eq := f₂.trans e₂.2.2.2.1.symm
    separation_eq := f₆.trans (hκ.symm.trans (congrArg CapConstants.r e₁.2.2.2.symm)) },
    e₁,e₂,⟨e₃,e₄,e₅,e₆,e₇,e₈⟩,⟨f₁,f₄,f₅⟩,⟨g₃,g₄,g₅,g₆⟩,g₇⟩

/-! ### Prepared prefixes -/

/-- **Definition** `st:p1-pullback:domain`, the data of a prepared prefix. The four fields concern
the same prefix, with the constants of `C`. The datum `sectors` of field (1) supplies the split of
the transport records and of the cap and pair estimates in field (4). The powers, the threshold
`r_*` and the partitions of diameter `d₀` are the ones of `C` and of the prefix in all fields. -/
structure PreparedData (C : PreparedChoices p) {S η : ℝ}
    (X : SignedPrefix C.toPrefixChoices S η) where
  /-- `η ≤ η₀`. The size of a signed prefix is positive. -/
  size : η ≤ C.η₀
  /-- Field (1), the angular and buffered estimates at the actual size of the signed cap. -/
  h : ℝ
  sectors : SectorDatum C.toOpticalChoices X h
  angular : sectors.Estimates C.tests
  /-- Field (2), the face and exterior data. -/
  faces : FaceField C.toOpticalChoices X
  /-- Field (3), the section estimates and the margins for the ordered pairs. -/
  single : SectionField X C.Kf C.Kch C.base
  /-- Field (4), the products, with the spatial slots of the fields `X^o, Y^o` of field (1) and one
  interval `[lo,hi]` of labels. -/
  lo : ℝ
  hi : ℝ
  products : ProductField C.products X (fun q θ => slots (sectors.inner q θ))
    (fun q θ => slots (sectors.rest q θ)) lo hi

/-- **Definition** `st:p1-pullback:domain`. A signed prefix is prepared for the choices `C`. -/
def IsPrepared (C : PreparedChoices p) {S η : ℝ} (X : SignedPrefix C.toPrefixChoices S η) : Prop :=
  Nonempty (PreparedData C X)

private theorem slots_sum (F G : Event [×2]→L[ℝ] ℝ) : slots (F + G) = slots F + slots G := by
  have h₁ : untwo (F + G) = untwo F - (-1:ℝ) • untwo G := by
    rw [map_add]
    module
  have h₂ : TransportCap.spatial (untwo (F + G)) =
      TransportCap.spatial (untwo F) + TransportCap.spatial (untwo G) := by
    rw [h₁,TransportCap.spatial_sub,TransportCap.spatial_smul]
    module
  exact congrArg Prod.fst h₂

namespace PreparedData

variable {C : PreparedChoices p} {S η : ℝ} {X : SignedPrefix C.toPrefixChoices S η}
    (d : PreparedData C X)

include d in
/-- `0 < η ≤ η₀`, and `η` is at most `1/64` and the thresholds of the four fields. -/
theorem sizes : η ∈ Ioc 0 C.η₀ ∧ η ≤ 1/64 ∧ η ≤ C.tests.η ∧ η ≤ C.ηcap ∧ η ≤ C.ηbroad ∧
    η ≤ C.ηext := by
  obtain ⟨-,h₁,h₂,h₃,h₄,h₅⟩ := C.η₀_spec
  exact ⟨⟨X.size.1,d.size⟩,d.size.trans h₁,d.size.trans h₂,d.size.trans h₃,d.size.trans h₄,
    d.size.trans h₅⟩

include d in
/-- Field (1) as a predicate on the prefix. -/
theorem sectorField : SectorField C.toOpticalChoices X := ⟨d.h,d.sectors,d.angular⟩

/-- The split of field (4) is the one of field (1) at every angle. Its spatial slots have the sum
`χ̂` on the closed slab. -/
theorem split {q : Event} (hq : q.1 ∈ Icc 0 S) (θ : Sphere) : X.transport.hat q θ =
    (slots (d.sectors.inner q θ) + slots (d.sectors.rest q θ),0) := by
  have h₁ : X.transport.hat q θ =
      TransportCap.spatial (untwo (d.sectors.inner q θ + d.sectors.rest q θ)) := by
    rw [d.sectors.split hq θ,untwo_two]
    rfl
  exact h₁.trans (Prod.ext (slots_sum _ _) rfl)

/-- The adapted frame of the connection estimates is the frame of field (1). -/
def frame : SliceFrame X.datum.slab := d.sectors.frame

theorem frame_small : d.frame.Small η := d.sectors.frame_small

/-- The prepared pair of the first adjoint for an ordered pair of separated centres. It has the
prefix, the split and the interval of labels of the prepared data. -/
def pairDatum (o : PairChoice X) : PairDatum C.toPrefixChoices C.products where
  S := S
  η := η
  X := X
  Xo q θ := slots (d.sectors.inner q θ)
  Yo q θ := slots (d.sectors.rest q θ)
  lo := d.lo
  hi := d.hi
  field := d.products
  pair := o

/-- The opposite order belongs to the same prepared data. -/
theorem pairDatum_swap (o : PairChoice X) : d.pairDatum o.swap = (d.pairDatum o).swap := rfl

end PreparedData

/-! ### Requirements without pairs -/

section Pairs

variable {C : PrefixChoices p} {S η : ℝ} {X : SignedPrefix C S η}

/-- The pair quantifier occurs only in the chord comparison of field (3) and in the difference of
the centres in field (4). If there are no separated pairs, these two requirements are void. The
margins, the bounds on all sections and all requirements on individual caps, faces and angles
remain. -/
theorem requirements_without_pairs
    (H : ∀ j k, (X.system j).orderedPairs ((X.system j).Ω k) = ∅) (κ : ProductConstants)
    (Xo Yo : Event → Sphere → Tensor Space 0 2) (lo hi : ℝ) :
    (SectionField X κ.Kf κ.K κ.A ↔ Margins C.caps κ.Kf κ.K κ.A ∧
      ∀ t ∈ Icc 0 S, ∀ (v : ℝ) (θ : Sphere),
        eLpNorm (fun x => screenTurnLength X.phase θ (t,x)) 2 (X.area t v θ) +
          eLpNorm (fun x => normalTurnLength X.phase θ (t,x)) 2 (X.area t v θ) ≤
            ENNReal.ofReal (κ.Kf * η)) ∧
    (ProductField κ X Xo Yo lo hi ↔ (κ.r₀ = C.caps.r ∧ X.FaceInput κ.Kf κ.Raff ∧
        SectionField X κ.Kf κ.K κ.A) ∧
      (∃ (hK : X.ComparedAt κ.Ktr) (hχ : ∀ x, ‖fderiv ℝ C.χ₀ x‖ ≤ κ.Ksh)
        (I : X.LabelInterval lo hi), ∀ s : CapChoice X, CapBounds κ I hK hχ Xo Yo s) ∧
      hi - lo ≤ κ.ℓ ∧
      (∀ (r : ℕ) (q : Event), q.1 ∈ Icc 0 S → ∀ θ, |X.f r q θ| ≤ κ.Kf * X.e r) ∧
      X.slopeSum ≤ ENNReal.ofReal (κ.Kf * η) ∧
      (∀ Z : CapInputs.CapField, ∀ d ∈ ({2,4,6} : Set ℝ≥0∞),
        X.charted.own univ d (X.charted.size Z) ≤ ENNReal.ofReal (κ.K₁ * η)) ∧
      (∀ (r : ℕ) (θ : Sphere) (v : ℝ), ∀ t ∈ Icc 0 S,
        eLpNorm (fun x => X.charted.gradient (fun q => X.f r q θ) (t,x)) 2 (X.area t v θ) ≤
          ENNReal.ofReal (κ.Csec * X.e r)) ∧
      ∀ (r : ℕ) (θ : Sphere) (v : ℝ), (X.charted.charts.chart θ).faceR v
        (fun q => X.charted.gradP θ (fun q => X.f r q θ) q) ≤ ENNReal.ofReal (κ.Csec * X.e r)) := by
  have he : IsEmpty (PairChoice X) := pairChoice_empty H
  refine ⟨⟨fun h => ⟨h.margins,h.sections⟩,fun h => ⟨h.1,h.2,fun j k o ho => ?_⟩⟩,
    fun h => ⟨⟨h.threshold,h.face,h.single⟩,⟨h.compared,h.cutoff,h.interval,h.caps⟩,h.length,
      h.bounded,h.slopes,h.own,h.gradient,h.ray⟩,?_⟩
  · rw [H] at ho
    exact absurd ho (Finset.notMem_empty o)
  · rintro ⟨⟨h₁,h₂,h₃⟩,⟨h₄,h₅,h₆,h₇⟩,h₈,h₉,h₁₀,h₁₁,h₁₂,h₁₃⟩
    exact ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₈,h₉,h₁₀,h₁₁,h₇,fun o => he.elim o,h₁₂,h₁₃⟩

end Pairs

/-! ### The two domains -/

/-- A signed prefix of any length and size, extension sign and branch for the choices `C`, with
`p`, `j`, a cell `Ω` and a spectral datum `h₀` on it. -/
structure PrefixPoint (C : PreparedChoices p) where
  S : ℝ
  η : ℝ
  X : SignedPrefix C.toPrefixChoices S η
  spectral : SpectralChoice X

/-- **Definition** `st:p1-pullback:domain`, the uniform domain for the fixed constants `C`. It
contains every prepared signed prefix, for both signs and both increasing branches, with all
`p,j,Ω,h₀`. -/
def uniformDomain (C : PreparedChoices p) : Set (PrefixPoint C) := {x | IsPrepared C x.X}

/-- **Definition** `st:p1-pullback:domain`, the domain of a signed datum. The cap input `I`
determines the selected extension `I.w`, and the sign is `q`. -/
def datumDomain (C : PreparedChoices p) (I : CutoffInput p) (q : Sign) : Set (PrefixPoint C) :=
  {x ∈ uniformDomain C | x.X.cap = I ∧ x.X.q = q}

/-- The domain of a signed datum is a subset of the uniform domain, which is the union of these
subsets. Membership does not depend on `p,j,Ω,h₀`. -/
theorem domain_spec (C : PreparedChoices p) :
    (∀ I q, datumDomain C I q ⊆ uniformDomain C) ∧
    (⋃ (I : CutoffInput p) (q : Sign), datumDomain C I q) = uniformDomain C ∧
    ∀ {S η : ℝ} (X : SignedPrefix C.toPrefixChoices S η) (s : SpectralChoice X),
      ((⟨S,η,X,s⟩ : PrefixPoint C) ∈ uniformDomain C ↔ IsPrepared C X) ∧
      ∀ I q, (⟨S,η,X,s⟩ : PrefixPoint C) ∈ datumDomain C I q ↔
        IsPrepared C X ∧ X.cap = I ∧ X.q = q := by
  refine ⟨fun I q x hx => hx.1,Set.ext fun x => ?_,fun X s => ⟨Iff.rfl,fun I q => Iff.rfl⟩⟩
  simp only [mem_iUnion]
  exact ⟨fun ⟨I,q,hx⟩ => hx.1,fun hx => ⟨x.X.cap,x.X.q,hx,rfl,rfl⟩⟩

end Curvature.Aggregation
