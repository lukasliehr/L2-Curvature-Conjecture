import Curvature.Initial.ScalarPacket.Band
import Curvature.Initial.ScalarPacket.Labels

/-!
# Choosing one threshold and one band constant

The separation is fixed at the maximum of the finite list and
the rounded cap width. The profile, band and far-test constants
are then fixed before the input is introduced.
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

variable {P : Parameters} {ε C K B R : ℝ} {D : Input P ε} {W : Word}
    {N : Partitions} {L : ℕ}

structure Plan (P : Parameters) (N : Partitions) where
  L : ℕ
  valid : N.valid L
  δ : ℝ
  threshold : δ ∈ Ioc (0:ℝ) P.ε₀
  coefficient : Test → ℝ
  coefficient_one : ∀ i, 1 ≤ coefficient i
  K : ℝ
  K_one : 1 ≤ K
  B : ℝ
  B_one : 1 ≤ B
  profiles : ∀ (i : Test) {ε : ℝ} (D : Input P ε), Sizes D i.word K
  tests : ∀ (i : Test) {ε : ℝ} (D : Input P ε), ε ≤ δ →
    ∀ hb, FarPacket.Result D i.word N 2 L (coefficient i) hb
  bands : ∀ (i : Test) {ε : ℝ} (D : Input P ε), ε ≤ δ → Band D i.word B

theorem plan (hf : ∀ W, FarPacket.Statement P W N 2) : Nonempty (Plan P N) := by
  classical
  have hn : (Finset.univ : Finset Test).Nonempty := ⟨.base (.main .scalar),Finset.mem_univ _⟩
  have hh (i : Test) := hf i.word
  unfold FarPacket.Statement at hh
  choose L hL δ hδ A hA h using hh
  choose K hK hk using fun i : Test => SmoothProfile.words P i.word
  obtain ⟨i,_,hi⟩ := Finset.univ.exists_max_image L hn
  obtain ⟨j,_,hj⟩ := Finset.univ.exists_min_image δ hn
  obtain ⟨k,_,hu⟩ := Finset.univ.exists_max_image K hn
  let l := max (L i) ⌈2 * N.C⌉₊
  have hv : N.valid l := (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right ..))
  have hs (a : Test) : L a ≤ l := (hi a (Finset.mem_univ _)).trans (le_max_left ..)
  have ht (a : Test) {ε : ℝ} (D : Input P ε) (he : ε ≤ δ j) (hb : Bounded (amplitude D a.word)) :=
    h a (hs a) hv D (he.trans (hj a (Finset.mem_univ _))) hb
  obtain ⟨b,_,hB⟩ := Finset.univ.exists_max_image (fun a => bandCost N l (A a)) hn
  exact ⟨⟨l,hv,δ j,hδ j,A,hA,K k,hK k,bandCost N l (A b),bandCost_one N l (hA b),
    fun a {_} D => enlarge (hk a D) (hu a (Finset.mem_univ _)),ht,
    fun a {_} D he => band_estimate (hA a) (ht a D he) (hB a (Finset.mem_univ _))⟩⟩

namespace Plan
variable (p : Plan P N)

abbrev scalarLabel : Test := .base (.main .scalar)
abbrev A (p : Plan P N) := p.coefficient scalarLabel

theorem A_one : 1 ≤ p.A := p.coefficient_one _

theorem constant_tests (D : Input P ε) (he : ε ≤ p.δ) :
    P2 D.phase plus Symbol.one.bounded N 2 p.L (p.A*ε) ∧
    P3 D.phase plus Symbol.one.bounded N 2 p.L (p.A*ε) := by
  have hs := p.profiles scalarLabel D
  have hh := p.tests scalarLabel D he (WordDerivatives.bounded hs)
  have hi : scalarLabel.word = one := rfl
  have h₂ := hh.p2
  have h₃ := hh.p3
  simp only [hi,one_size,mul_one,one_eq] at h₂ h₃
  exact ⟨h₂,h₃⟩

theorem long (h : High P p.K p.B R) (D : Input P ε) (he : ε ≤ p.δ) (l : Label)
    (hb : Bounded (amplitude D l.word)) :
    P6 D.phase plus hb (R * (l.word.V ε)^2) :=
  h D l.word (p.profiles (.base l) D) (fun j => p.profiles (.transport l j) D)
    (p.bands scalarLabel D he) (p.bands (.base l) D he)
    (fun j => p.bands (.transport l j) D he) (fun j => p.bands (.rate l j) D he) hb

end Plan

end Curvature.Initial.ScalarPacket
