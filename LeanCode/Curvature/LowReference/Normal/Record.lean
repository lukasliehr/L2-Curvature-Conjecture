import Curvature.LowReference.Normal.Collars
import Curvature.LowReference.Normal.Development
import Curvature.LowReference.Normal.Input
import Curvature.LowReference.Normal.Slab

/-!
# The normal record of a provisional product

For `st:fd180-5:normal`. A provisional product of a signed datum at the numbers of
`st:fd180-5:choices` with `max(η,β) ≤ δ_pre` is a selected datum for the unsigned input
`(g_o,k_o)`, the sign q and the numbers `C_I`, `C_prep`, `C₀`, M, ε, `d_*`. Its slab, labels and
phases are those of the product, and its collars are the members of the framed cover. It is a
normal record with the original parameters.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology Matrix.Norms.Frobenius
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.LowReference.Selected

attribute [-instance] Strategy.Selected.intervalCharts Strategy.Selected.intervalManifold

open Harmonic (X)
open Initial.Annulus (Parameters)
open Strategy.NormalGraph (CollarCover parametrization)
open Terminal (InputChoices PreparedInput)

universe u

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {P : InputChoices p}

namespace SelectedProduct

variable {N : BufferNumbers} {D : PreparedInput P} {a : ℝ} (R : SelectedProduct.{u} N D a)

/-- The framed cover of the product is a collar cover of the framed product of the slab in its
labels, with the same intervals, Fermi fields and logarithms. -/
def collars : CollarCover (R.slab.framed R.label) :=
  NormalCollars.collarCover (boundsPrefix R.label_prefix R.bounds.choose_spec.choose_spec)
    (coverPrefix R.label_prefix R.framed.cover)

/-- The distortion of the framed product of the slab in its labels is `D(a)`. -/
theorem framed_distortion : (R.slab.framed R.label).distortion = R.distortion a :=
  (Strategy.Selected.distortion_framed R.slab (R.slab.coords_product R.label)).symm.trans
    (R.distortion_eq le_rfl)

/-- The clock of the slab is smooth. -/
theorem clock_smooth : SmoothScalar (𝓡∂ 4) R.slab.t := R.framed.smooth

end SelectedProduct

end Curvature.LowReference.Selected

namespace Curvature.NormalRecord.PrefixParameters.Admissible

attribute [-instance] Strategy.Selected.intervalCharts Strategy.Selected.intervalManifold

open Harmonic (X)
open Initial.Annulus (CutoffInput Parameters)
open LowReference (NormalDevelopment.change)
open LowReference.Selected (SignedDatum)
open Strategy (InitialPair)
open Strategy.NormalGraph (normalized_data parametrization)
open Strategy.Provisional (Choices)
open Strategy.Selected (Datum joined signed)

universe u

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

/-- The prepared seed depends only on the input. -/
theorem seed_congr (P : Choices p) {D D' : CutoffInput p} (he : D = D')
    (h : D.d.η.toReal ≤ P.threshold) (h' : D'.d.η.toReal ≤ P.threshold) : P.U D h = P.U D' h' := by
  subst he
  rfl

variable {V : PrefixParameters p} (h : V.Admissible.{u}) {η₀ : ℝ} {hη : η₀ ∈ Ioc (0:ℝ) 1}
    {Y : SignedDatum A (h.signedNumbers hη)} (hδ : max Y.η Y.β ≤ V.δpre)
    {hY : Y.Prepared V.common.cap.input} {S : ℝ} (R : Y.ProvisionalProduct.{u} hY S)

include hδ in
theorem signed_threshold :
    (signed (Y.unsigned hY) Y.sign).d.η.toReal ≤ V.low.choices.threshold := by
  rw [Y.unsigned_signed hY]
  exact ((Y.prepared_pair hY).2.2.2.trans_le (h.datum_threshold hδ).2).trans (min_le_right _ _)

include hδ in
/-- The seed of the signed input is the seed of the preparation. -/
theorem signed_seed : (Y.prepared hY).U = V.low.choices.U (signed (Y.unsigned hY) Y.sign)
    (h.signed_threshold hδ) :=
  (Y.prepared hY).U_preparation.trans (seed_congr V.low.choices (Y.unsigned_signed hY).symm _ _)

/-- The reference slab of the product with the frame constant `C_I`. -/
abbrev normalSlab : Strategy.ReferenceSlab.{u} A V.low.CI Y.ε :=
  R.product.referenceAt V.low.one_le_CI R.provisional.time Y.scales.2.2.2.2.2.1 (Y.buffer_le hY)

/-- The selected datum of a provisional product: the unsigned input `(g_o,k_o)`, the sign q and the
slab, labels, phases and collars of the product. -/
def normalDatum : Datum.{u} V.low.choices (h.datumNumbers Y) where
  D := Y.unsigned hY
  small := by
    rw [(Y.unsigned_size hY).1]
    refine (ENNReal.ofReal_mul (zero_le_two.trans V.low.two_le_Cprep)).symm.trans_le ?_
    exact ENNReal.ofReal_le_ofReal (h.datum_sizes hδ).1.2.1
  s := Y.sign
  threshold := h.signed_threshold hδ
  R := h.normalSlab R
  pair := congrArg (InitialPair.physical p) (Y.unsigned_signed hY).symm
  seed x θ := (R.product.referenceAt_seed V.low.one_le_CI R.provisional.time
    Y.scales.2.2.2.2.2.1 (Y.buffer_le hY) x θ).trans
      (congrArg (fun U : X × Angular.Sphere → ℝ => -U (x,-θ)) (h.signed_seed hδ))
  development := NormalDevelopment.change R.product.development
    (normalized_data (joined (Y.unsigned hY)) Y.sign.property.symm).1 (Y.unsigned_dilation hY).1
    (Y.unsigned_dilation hY).2 (parametrization (R.product.slab.coords_product R.product.label))
    (fun x => R.product.coords_eq ⟨⟨le_rfl,R.product.positive.le⟩,mem_univ x⟩)
    (fun x => (R.product.coords_eq ⟨⟨le_rfl,R.product.positive.le⟩,mem_univ x⟩).trans
      (R.product.start_point x))
  smooth := R.product.clock_smooth
  collars := R.product.collars
  shear := R.product.framed_distortion.trans_le
    (R.provisional.shear S ⟨R.product.positive.le,le_rfl⟩)
  bootstrap := R.provisional.reference_bootstrap V.low.one_le_CI R.provisional.time
    Y.scales.2.2.2.2.2.1 (Y.buffer_le hY)

/-- The normal record of a provisional product, at the original parameters. -/
def normalRecord : Record.{u} V.multipliers Y.ε :=
  .ofDatum Y.scales.2.2.2.2.2.1 (h.normalDatum hδ R)
    (((h.datumNumbers_eq Y).2.2.1.trans_le (h.datum_sizes hδ).2.1).trans
      ((min_le_left _ _).trans (by norm_num)))
    h.common.cap.extension_le
    ((mul_le_mul_of_nonneg_left (h.datum_sizes hδ).1.2.2.1
      (zero_le_one.trans V.low.one_le_K₀)).trans (h.datum_sizes hδ).2.2.2)
    h.tolerance (h.distortion.trans V.common.d₀_le.2.2.2.1)
    ((h.datum_sizes hδ).2.2.1.trans V.common.m₀_le.2.1)

end Curvature.NormalRecord.PrefixParameters.Admissible
