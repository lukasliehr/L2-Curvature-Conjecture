import Curvature.Main.Higher
import Curvature.Registration.Prefix.Induction

/-!
# A higher estimate from finiteness on every included leaf

Lemma 137.45 (`st:zp-s208:prefix-estimate`). Fix all constants from
the low record and its preparation. The dependence on a single
physical interval enters only in the proof of the guarantee, after
the sequence of constants has been defined.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Main.LowRecord

open Harmonic (X)
open Temporal (Leaf)
local notation "S₃" => 𝓘(ℝ,X)
universe u v w z a b
variable (L : LowRecord.{u,v,w,z,a,b})

def orderConstant (j : ℕ) :=
  (L.higherRadius^j)⁻¹ * L.W.higher.C L.C_pos.le (inv_pos.mpr L.C_pos) L.T₀ j

theorem orderConstant_ge (j : ℕ) : 1 ≤ L.orderConstant j := by
  have hr := L.higherRadius_mem.1
  have hu : L.higherRadius ≤ 1 := L.higherRadius_mem.2.trans (min_le_left _ _)
  exact one_le_mul_of_one_le_of_one_le (one_le_inv₀ (by positivity) |>.mpr
    (pow_le_one₀ hr.le hu)) (L.W.higher.C_ge ..)

section

variable {E : Type v} {H : Type w} {Y : Type z}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace Y] [ChartedSpace H Y]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ Y]
    [T2Space Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    {D : MaximalData.{u}} {J : Time.Forward} {g : BilinearField I Y}
    {t : Y → ℝ} {ι : D.M → Y} {F : ℝ × D.M → Y}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold S₃ ∞ (Leaf J.toDomain t s)]
    (d : Development D I J g t ι F)

theorem prefix_estimate (he : D.AsymptoticallyFlat) (hp : D.P 0 ≤ ENNReal.ofReal L.M)
    (hv : ENNReal.ofReal L.v ≤ volumeRadius D.metric 1)
    {m : ℕ} (hm : 1 ≤ m) (hi : D.P m < ⊤)
    {b : ℝ} (hb : b ∈ Ioc (0:ℝ) L.T₀) (hJ : J.carrier = Icc 0 b)
    (hd : d.Smooth) (ha : d.Admissible) (hf : ∀ s : J, d.H s m < ⊤) :
    (⨆ s : J, d.H s m) ≤ ENNReal.ofReal (L.orderConstant m) * D.P m ∧
    ENNReal.ofReal (L.orderConstant m) * D.P m < ⊤ :=
  ⟨L.W.higher.original_estimate L.C_pos.le (inv_pos.mpr L.C_pos) L.T₀
    (L.physicalPrefix d he hp hv hb hJ hd ha hi hf) hm le_rfl,
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hi⟩

end

def higher : HigherChoice L where
  A := L.orderConstant
  positive m _ := zero_lt_one.trans_le (L.orderConstant_ge m)
  estimate := by
    intro D he hp hv m hm hi b hb J hJ E H Y _ _ _ _ _ _ I _ _ _ _ _ g t ι F _ _ d hd ha hf s
    exact (le_iSup (fun u => d.H u m) s).trans (L.prefix_estimate d he hp hv hm hi hb hJ hd ha hf).1

theorem higher_exists : Nonempty (HigherChoice L) := ⟨L.higher⟩

end Curvature.Main.LowRecord
