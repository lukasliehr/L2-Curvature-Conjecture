import Curvature.Initial.ScalarPacket.Derivative

/-!
# All six amplitudes and the Gram comparison on the plus branch

Add the extensions of one and of the lapse-speed error through
their common weak derivative identity. All six estimates then
hold with the same constant.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ScalarPacket
open Angular (Sphere Space)
open PacketInput (Parameters Input Word)
open Bounds (Profile State Bounded)
open ScalarAssembly (Partitions band BallSupport extended P1 P2 P3 P5 P6 Symbol)
open GlobalGram (Operator Agrees)
open SmoothProfile (Sizes)
open Optical.NormalData (plus minus)
open WordDerivatives (amplitude)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

open ScalarAssembly (mem_of_extended)
open ScalarSigns (timesRadius)
open WordDerivatives (Bound)
open Sobolev (HasWeakGradient HasWeakDeriv Hs)
variable {P : Parameters} {ε C K B A R : ℝ} {D : Input P ε} {W : Word}
    {N : Partitions} {L : ℕ}

theorem add_bound {F G : Space → ℂ} (h : Bound F K) (g : Bound G C) :
    Bound (F+G) (K+C) := by
  obtain ⟨u,hu⟩ := h.one
  obtain ⟨v,hv⟩ := g.one
  obtain ⟨X,hX,hx⟩ := h.gradient
  obtain ⟨Y,hY,hy⟩ := g.gradient
  refine ⟨h.mem.add g.mem,⟨u+v,?_⟩,X+Y,?_,(norm_add_le ..).trans (add_le_add hx hy)⟩
  · rw [map_add,hu,hv,MemLp.toLp_add]
  refine ⟨((h.mem.add g.mem).locallyIntegrable (by norm_num)).locallyIntegrableOn _,fun j => ?_⟩
  refine ((hX.2 j).add (hY.2 j)).congr .rfl (ae_restrict_of_ae ?_)
  filter_upwards [Lp.coeFn_add X Y] with x he
  rw [he,Pi.add_apply,PiLp.add_apply]

theorem speed_bound (hK : 1 ≤ K) (hu : ∀ l : Label, Upper D l.word K)
    (hs : ∀ i : Label, Sizes D i.word C) (hb : Bounded (amplitude D speed))
    (f : Bounds.D) :
    extended (D.phase.T plus hb f) ≤ ENNReal.ofReal (2*derivativeCost K C * speed.V ε) * ‖f.val‖ₑ ∧
    Bound (D.phase.T plus hb f) (2*derivativeCost K C * speed.V ε * ‖(timesRadius f).val‖) := by
  have ha : Bounded (amplitude D one) := WordDerivatives.bounded (hs (.main .scalar))
  have hl : Bounded (amplitude D lapse) := WordDerivatives.bounded (hs (.main .temporal))
  obtain ⟨ha',ha''⟩ := estimate_primary hK hu hs .scalar ha f
  obtain ⟨hl',hl''⟩ := estimate_primary hK hu hs .temporal hl f
  simp only [Primary.word,one_size,lapse_size,mul_one] at ha' ha'' hl' hl''
  have hp : 0 ≤ derivativeCost K C := zero_le_one.trans (hK.trans (le_max_left ..))
  have he := mul_le_of_le_one_right hp D.small.2
  rw [speed_split D hb ha hl,speed_size,mul_one]
  constructor
  · refine (eLpNorm_add_le ha''.mem.1 hl''.mem.1 (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans
      ((add_le_add ha' (hl'.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal he) _))).trans_eq ?_)
    rw [← add_mul,← ENNReal.ofReal_add hp hp,two_mul]
  exact weaken (add_bound ha'' hl'') (by
    rw [← add_mul,two_mul]
    exact mul_le_mul_of_nonneg_right (add_le_add le_rfl he) (norm_nonneg _))

theorem plus_estimates (hK : 1 ≤ K) (hu : ∀ l : Label, Upper D l.word K)
    (hs : ∀ i : Label, Sizes D i.word C)
    (hm : ∀ f : Bounds.D, |lpNorm (D.phase.M plus f) 2 volume ^ 2 - ‖f.val‖^2| ≤ 1/4*‖f.val‖^2) :
    Plus D (2*derivativeCost K C) := by
  have hp : 1 ≤ derivativeCost K C := hK.trans (le_max_left ..)
  have he : derivativeCost K C ≤ 2*derivativeCost K C :=
    le_mul_of_one_le_left (zero_le_one.trans hp) (by norm_num)
  refine ⟨hp.trans he,?_,hm⟩
  rintro W (rfl|⟨i,rfl⟩) hb f
  · exact speed_bound hK hu hs hb f
  obtain ⟨h₁,h₂⟩ := estimate_primary hK hu hs i hb f
  have hl := mul_le_mul_of_nonneg_right he (D.small.1.le.trans (i.word.size D.small).1)
  exact ⟨h₁.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hl) _),
    weaken h₂ (mul_le_mul_of_nonneg_right hl (norm_nonneg _))⟩

theorem plus_branch (hf : ∀ W, FarPacket.Statement P W N 2)
    (hH : HighSupply P) (hI : IsometrySupply P N) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ δ ∈ Ioc (0:ℝ) P.ε₀, ∀ {ε : ℝ} (D : Input P ε), ε ≤ δ → Plus D C := by
  obtain ⟨p⟩ := plan hf
  obtain ⟨R,hR,h⟩ := hH p.K_one p.B_one
  have hu := upperCost_one p.B_one hR
  obtain ⟨δ,hd,hi⟩ := hI hu p.A_one hR p.valid
  have hk : 1 ≤ derivativeCost (upperCost p.B R) p.K := hu.trans (le_max_left ..)
  refine ⟨2 * derivativeCost (upperCost p.B R) p.K,one_le_mul_of_one_le_of_one_le (by norm_num) hk,
    min p.δ δ,⟨lt_min p.threshold.1 hd,(min_le_left ..).trans p.threshold.2⟩,fun D he => ?_⟩
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp he
  exact plus_estimates hu (p.upper_bound hR h D h₁) (fun l => p.profiles (.base l) D)
    (p.scalar_gram hR h D h₁ hi h₂)

end Curvature.Initial.ScalarPacket
