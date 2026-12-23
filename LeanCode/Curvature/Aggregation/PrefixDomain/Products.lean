import Curvature.Aggregation.PrefixDomain.CapNormal
import Curvature.Aggregation.PrefixDomain.CapRows
import Curvature.Aggregation.PrefixDomain.Choices

/-!
# The product field of a signed prefix

Lemma `st:fd147-3:domain`, field (4). On every individual cap the transport record, the estimates
of the prefix and the increments of the common buffer give the six individual records. They have
the constants of the parameters and one number `N.a`, which dominates the constants of all
suppliers. With the section field, the label interval, the lapse row and the volume bound of the
centres they form the product field.
-/

open MeasureTheory Set
open scoped ENNReal
noncomputable section
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

universe u

namespace Curvature.Aggregation.PrefixDomain

open Angular (Space Sphere)
open Initial.Annulus (Parameters)
open Optical.NormalData (Event)
open PrefixData (CapRecord FullChoices)
open TransportCap (tensorLength)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {G : FullChoices.{u} p}

/-- The number `N.a` dominates the prefactor of the centre estimates, twice the constant `a` of the
estimates of the prefix, the constant `D` of the null derivative and `K_sh`. -/
structure DomainNumbers.Dominates (N : DomainNumbers G) (a D : ℝ) : Prop where
  prefactor : 8 * max 1 (√G.comparisons.K * G.comparisons.Ca) ≤ N.a
  supplied : 2 * a ≤ N.a
  null : D ≤ N.a
  split : G.comparisons.Ksh ≤ N.a

section Caps

variable (N : DomainNumbers G) {S η lo hi a D : ℝ} {Z : SignedPrefix G.choices.signed S η}
    (I : Z.LabelInterval lo hi) (hK : Z.ComparedAt G.comparisons.K)
    (hχ : ∀ x, ‖fderiv ℝ G.χ₀ x‖ ≤ G.comparisons.Ksh) {Xo Yo : Event → Sphere → Tensor Space 0 2}

/-- The individual records of one cap. -/
theorem capBounds (hN : N.Dominates a D) (hD₁ : 1 ≤ D)
    (hD : NullConstant G.comparisons.K G.comparisons.Ksh G.comparisons.A₀ G.comparisons.prefactor D)
    (hZ : Z.Supplied a) (s : CapChoice Z) (hc : s.Chord G.comparisons.K) (hi : s.Increments a)
    (hR : CapRecord (s.transportCap hK hc) (Z.localizerAt G.comparisons.one_le_Ksh hχ) Xo Yo
      G.comparisons.Ca G.comparisons.A₀ G.comparisons.prefactor) :
    CapBounds N.products I hK hχ Xo Yo s := by
  have h₀ : 0 ≤ √G.comparisons.K * G.comparisons.Ca :=
    mul_nonneg (Real.sqrt_nonneg _) (zero_le_one.trans G.comparisons.one_le_Ca)
  have h₁ : 4 * max 1 (√G.comparisons.K * G.comparisons.Ca) ≤ N.a := by
    linarith [hN.prefactor,le_max_left 1 (√G.comparisons.K * G.comparisons.Ca)]
  have h₂ : G.comparisons.K ≤ G.comparisons.A := G.one_le.2.1
  exact {
    chord := hc
    chord_transport := hc
    transport := hR.physical
    lapse := CapChoice.lapse_estimates hR hZ N.products.single rfl h₀ hN.prefactor hN.supplied hc
    scalar := CapChoice.scalar_bounds hR hZ h₂ h₀ h₁ hN.supplied
    geometry := CapChoice.geometry_bounds hR hZ hi hN.supplied hN.split
    normal := CapChoice.normal_bounds hR hZ hD (max_le h₂ G.comparisons.A₀_le_A) h₀ h₁ hN.null
      (zero_le_one.trans hD₁) hN.supplied }

include I in
/-- Field (4). The records on the caps are given for the comparison constant of the prefix. -/
theorem productField (hN : N.Dominates a D) (hD₁ : 1 ≤ D)
    (hD : NullConstant G.comparisons.K G.comparisons.Ksh G.comparisons.A₀ G.comparisons.prefactor D)
    (hZ : Z.Supplied a) (hF : Z.FaceInput G.comparisons.K (3/2))
    (hS : SectionField Z G.comparisons.K G.comparisons.K G.comparisons.A) (hl : hi - lo ≤ N.ℓ)
    (hb : ∀ (r : ℕ) (q : Event), q.1 ∈ Icc 0 S → ∀ θ, |Z.f r q θ| ≤ G.comparisons.K * Z.e r)
    (hs : Z.slopeSum ≤ ENNReal.ofReal (G.comparisons.K * η))
    (hc : ∀ s : CapChoice Z, s.Chord G.comparisons.K) (hn : ∀ s : CapChoice Z, s.Increments a)
    (hR : ∀ s : CapChoice Z, CapRecord (s.transportCap hK (hc s))
      (Z.localizerAt G.comparisons.one_le_Ksh hχ) Xo Yo G.comparisons.Ca G.comparisons.A₀
        G.comparisons.prefactor)
    (hY : ∀ o : PairChoice Z, eLpNorm (fun q => tensorLength Z.datum.slab q
      (Yo q (o.ν 0) - Yo q (o.ν 1),0)) 6 Z.dV ≤
        ENNReal.ofReal (N.a * η * ‖(o.ν 0 : Space) - o.ν 1‖)) :
    ProductField N.products Z Xo Yo lo hi := by
  have hη : 0 ≤ η := Z.size.1.le
  have ha : a ≤ N.a := by linarith [hN.supplied,hZ.one_le]
  exact {
    threshold := G.cap.r_eq.symm
    face := hF
    single := hS
    compared := hK
    cutoff := hχ
    interval := I
    length := hl
    bounded := hb
    slopes := hs
    own := fun F d hd => (hZ.own F d hd).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ha hη))
    caps := fun s => capBounds N I hK hχ hN hD₁ hD hZ s (hc s) (hn s) (hR s)
    centres := hY
    gradient := fun r θ v t ht => (hZ.gradient r θ v t ht).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ha (Z.e_pos r).le))
    ray := fun r θ v => (hZ.symbol_ray r θ v).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ha (Z.e_pos r).le)) }

end Caps
end Curvature.Aggregation.PrefixDomain
