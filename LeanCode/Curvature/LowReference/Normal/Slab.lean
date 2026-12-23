import Curvature.LowReference.Development.Agreement
import Curvature.LowReference.FramedReference.Result

/-!
# The reference slab at a given frame constant

For `st:fd180-5:normal`. A selected product on `[0,a]` with `a ≤ 1` and `C_buf d ≤ ε ≤ 1` is a
reference slab of size ε in the physical normalization for every frame constant `C ≥ 1`, because
the initial sum of (S5) is at most `C_buf d ≤ ε ≤ Cε`. For `C = C_buf` it is the reference slab of
`st:a30-framed-reference:windows`. All its fields are those of the product.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.LowReference.Selected

attribute [-instance] Strategy.Selected.intervalCharts Strategy.Selected.intervalManifold

open FramedReference (initial_frame)
open Harmonic (X)
open Initial.Annulus (Parameters)
open Strategy (InitialPair ReferenceSlab)
open Terminal (InputChoices PreparedInput)

universe u

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {P : InputChoices p}

namespace SelectedProduct

variable {N : BufferNumbers} {D : PreparedInput P} {a : ℝ} (R : SelectedProduct.{u} N D a)
    {C : ℝ} (hC : 1 ≤ C) (ha : a ≤ 1) {ε : ℝ} (hε : ε ∈ Ioc (0:ℝ) 1) (h : N.Cbuf * D.d ≤ ε)

include hC hε h in
/-- The condition (S5) with the constant C on the whole slab for the potential of the product. The
traces are the restrictions of its derivatives. -/
theorem initialFrame_at : R.slab.InitialFrame a R.B
    (fun b z => R.slab.grad R.B b (R.slab.X (0,z)))
    (fun b z => R.slab.grad (R.slab.full R.B) b (R.slab.X (0,z))) (C * ε) :=
  initial_frame R.potential (R.initial.trans
    (ENNReal.ofReal_le_ofReal (h.trans (le_mul_of_one_le_left hε.1.le hC))))

/-- The reference slab of a selected product with the frame constant `C ≥ 1`. -/
def referenceAt : ReferenceSlab.{u} A C ε where
  S := R.slab
  small :=
    { constant := hC
      size := hε
      time := ha
      connected := (R.data ε hε h).choose
      data := (R.data ε hε h).choose_spec
      coulomb := R.framed.coulomb
      initial := ⟨a,⟨R.positive,le_rfl⟩,R.B,_,_,R.initialFrame_at hC hε h⟩ }
  lapse_le := R.lapse_le
  label := R.label
  pair := .physical p D.input
  metric x := (R.label_fields x).1
  second x := (R.label_fields x).2
  seed w := -D.U (R.label.symm w.1,-w.2)
  smooth_seed := (D.U_smooth.comp ((R.label.symm.contMDiff.comp contMDiff_fst).prodMk
    (contMDiff_neg_sphere.comp contMDiff_snd))).neg
  phases := R.spacePhases
  plus y θ := (R.space_values y θ).1
  minus y θ := (R.space_values y θ).2.trans (by rw [neg_neg,neg_neg])

/-- The fields of the reference slab are those of the product, and for `C = C_buf` it is the slab
of `st:a30-framed-reference:windows`. -/
theorem referenceAt_fields : (R.referenceAt hC ha hε h).S = R.slab ∧
    (R.referenceAt hC ha hε h).pair = .physical p D.input ∧
    (R.referenceAt hC ha hε h).S.τ = a ∧
    R.referenceAt N.one_le ha hε h = R.reference ha hε h := ⟨rfl,rfl,rfl,rfl⟩

/-- The seed in the labels is `-U(x,-ω)`. -/
theorem referenceAt_seed (x : X) (θ : Angular.Sphere) :
    (R.referenceAt hC ha hε h).seed (R.label x,θ) = -D.U (x,-θ) := by
  change -D.U (R.label.symm (R.label x),-θ) = _
  rw [R.label.symm_apply_apply]

/-- The bootstrap bounds of a provisional product are the bounds of the reference slab. -/
theorem Provisional.reference_bootstrap {R : SelectedProduct.{u} N D a} {M d : ℝ}
    (H : R.Provisional M ε d) : (R.referenceAt hC ha hε h).Bootstrap M := fun s h₀ hs j hj =>
  (referenceValue_eq (R.referenceAt hC ha hε h) h₀ hs j).symm.trans_le (H.bootstrap s h₀ hs j hj)

end SelectedProduct

end Curvature.LowReference.Selected
