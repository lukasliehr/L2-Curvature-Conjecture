import Curvature.Aggregation.CapInputs.NormalPair
import Curvature.Aggregation.CompactNormal.Rows
import Curvature.Aggregation.GeometricRows.Compact

/-!
# The second adjoint of the normal seed on a cap pair

For Lemma `st:fm144-3:compact-normal`. For every pair of frequencies the integral of
`e^{iΦ} iafN'f'/λ'` over the slab is the integral of the nine rows less the difference of the
endpoint rows at `t = S` and `t = 0`. All rows are symbols of the Gram pairing, so their integrals
over the slab and the slices and over both annular caps converge absolutely and the identity can be
integrated in the frequencies.
-/

open MeasureTheory Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Aggregation.CompactNormal

open Angular (Space Sphere)
open CapInputs (ChartedSlab GeometryConstants GeometryPair pairing)
open GeometricRows (rowSymbol)
open Initial.Differentiate (unit)
open Optical Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.Canonical (domain domain_range)
open Optical.NormalData (Event)
open Optical.PhaseSlab (slabVolume sliceVolume)
open OrientedGram (AbsoluteRow CapWeights capPairs joint_smooth oscillation pairing_identity
  slabVolume_mem)
open PreparedPair (normalSymbol slab_seed)
open Slab (side)

section Identity

variable {S : ℝ} {hS : 0 < S} {D : NormalSlab (Time.Domain.closedInterval hS) Space Space}
    {P : SpherePhase D} {f g : Event → Sphere → ℝ} {Λ δ : ℝ} {ν ν' : Sphere}
    {η η' : Sphere → ℝ} {v : Space → ℂ} {K₀ : Set Space}

/-- The adjoint identity after both frequency integrations. The multiplier, the nine bulk rows and
the endpoint row have absolutely convergent integrals on the slab and on every slice. -/
structure NormalAdjoint (P : SpherePhase D) (η η' : Sphere → ℝ) (v : Space → ℂ)
    (f g : Event → Sphere → ℝ) : Prop where
  input : AbsoluteRow P η η' v (normalSymbol P f g)
  bulk : ∀ i, AbsoluteRow P η η' v (bulkSymbol P f g i)
  endpoint : AbsoluteRow P η η' v (endSymbol P f g)
  identity : pairing P η η' v (slabVolume D) (normalSymbol P f g) =
    (∑ i, pairing P η η' v (slabVolume D) (bulkSymbol P f g i)) -
      (pairing P η η' v ((sliceVolume D S).map (Prod.mk S)) (endSymbol P f g) -
        pairing P η η' v ((sliceVolume D 0).map (Prod.mk 0)) (endSymbol P f g))

variable (w : CapWeights Λ δ ν ν' η η' v) (hK : IsCompact K₀) (hf : P.JointFunction f)
    (hg : P.JointFunction g)
    (h₀ : ∀ q ∈ side (Icc 0 S) Space, q.2 ∉ K₀ → ∀ θ, f q θ = 0)
    (hd : ∀ q ∈ side (Icc 0 S) Space, ∀ z ∈ capPairs Λ δ ν ν',
      q ∈ domain P (unit z.1) (unit z.2))
include w hK hf hg h₀ hd

/-- The identity for one pair of frequencies. -/
theorem fixed_normal {z : Space × Space} (hz : z ∈ capPairs Λ δ ν ν') :
    ∫ q, oscillation P q (unit z.1) (unit z.2) ‖z.1‖ ‖z.2‖ *
        (normalSymbol P f g q z - ∑ i, bulkSymbol P f g i q z) ∂slabVolume D =
      -((∫ x, oscillation P (S,x) (unit z.1) (unit z.2) ‖z.1‖ ‖z.2‖ *
          endSymbol P f g (S,x) z ∂sliceVolume D S) -
        ∫ x, oscillation P (0,x) (unit z.1) (unit z.2) ‖z.1‖ ‖z.2‖ *
          endSymbol P f g (0,x) z ∂sliceVolume D 0) := by
  have n₁ := norm_pos_iff.mpr (w.nonzero hz).1
  have n₂ := norm_pos_iff.mpr (w.nonzero hz).2
  have hr (p : Event) (hp : p.1 ∈ Icc 0 S) := domain_range P (hd p ⟨hp,mem_univ _⟩ z hz).2
  obtain ⟨i₁,i₂,-,i₄⟩ := slab_seed P (θ := unit z.1) (θ' := unit z.2) (l := ‖z.1‖) (l' := ‖z.2‖)
    (fun p hp => (hr p hp).2.1) n₁ n₂ (joint_smooth hf (unit z.1)) (joint_smooth hg (unit z.2)) hK
      fun p hp hp' => h₀ p hp hp' _
  have e₁ (q : Event) : normalSymbol P f g q z = Complex.I * Canonical.a P q (unit z.1) *
      f q (unit z.1) * Canonical.normalSlope P (fun r => g r (unit z.2)) (unit z.2) q / ‖z.2‖ := by
    simp only [normalSymbol,Canonical.normalSlope]
    push_cast
    ring
  have e₂ (q : Event) (hq : q.1 ∈ Icc 0 S) : ∑ i, bulkSymbol P f g i q z =
      ((Canonical.seedBulk P (fun r => f r (unit z.1)) (fun r => g r (unit z.2)) q (unit z.1)
        (unit z.2) / (‖z.1‖ * ‖z.2‖ * Canonical.q P q (unit z.1) (unit z.2)) : ℝ) : ℂ) := by
    simp only [bulkSymbol,rowSymbol]
    rw [← Complex.ofReal_sum,← Finset.sum_div,← normalRow_sum P _ _ (hr q hq).2.2,div_div,
      mul_comm (Canonical.q P q (unit z.1) (unit z.2))]
  have e₃ (q : Event) : endSymbol P f g q z =
      ((f q (unit z.1) * Canonical.normalSlope P (fun r => g r (unit z.2)) (unit z.2) q /
        (‖z.1‖ * ‖z.2‖ * Canonical.q P q (unit z.1) (unit z.2)) : ℝ) : ℂ) := by
    simp only [endSymbol,rowSymbol,endRow]
    rw [div_div,mul_comm (Canonical.q P q (unit z.1) (unit z.2))]
  simp only [e₃]
  refine Eq.trans ?_ ((integral_sub i₁ i₂).trans (sub_eq_of_eq_add' (i₄.trans
    (sub_eq_add_neg _ _))))
  refine integral_congr_ae ?_
  filter_upwards [slabVolume_mem D] with q hq
  rw [e₁,e₂ q hq,mul_sub]
  rfl

/-- The second adjoint of the normal seed for symbols on a compact cylinder. -/
theorem normal_adjoint : NormalAdjoint P η η' v f g := by
  have hQ : ∀ z ∈ capPairs Λ δ ν ν', z.1 ≠ 0 ∧ z.2 ≠ 0 := fun _ hz => w.nonzero hz
  have h₁ := normalSymbol_pair P hQ hd hf hg h₀
  have h₂ := bulkSymbol_pair P hQ hd hf hg h₀ hK.isClosed
  have h₃ := endSymbol_pair P hQ hd hf hg h₀
  refine ⟨h₁.absolute w hK,fun i => (h₂ i).absolute w hK,h₃.absolute w hK,?_⟩
  refine (pairing_identity w hK h₁ h₃ h₂ fun z hz => fixed_normal w hK hf hg h₀ hd hz).trans ?_
  exact neg_add_eq_sub _ _

end Identity

/-- The adjoint identity on the cap pair of the geometry data. -/
theorem pair_adjoint {S Kg : ℝ} {G : ChartedSlab S Kg} {κ : GeometryConstants}
    (P : GeometryPair κ G) :
    NormalAdjoint G.phase (P.η 0) (P.η 1) P.spectral.v P.symbol.f P.symbol.f :=
  CompactNormal.normal_adjoint P.cap_weights P.ball_compact P.symbol.f_joint P.symbol.f_joint
    (fun q _ hq θ => P.scalar_off hq θ) fun q hq z hz => by
      obtain ⟨h₁,h₂⟩ := P.mem_pairs.mp hz
      obtain ⟨g₁,g₂,g₃⟩ := P.cap_gap hq.1 h₁.2 h₂.2
      exact ⟨⟨hq.1,mem_univ _⟩,g₁.trans_le (g₂.trans g₃)⟩

end Curvature.Aggregation.CompactNormal
