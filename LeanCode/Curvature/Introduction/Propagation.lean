import Curvature.Introduction.Propagation.Local.Restart
import Curvature.Introduction.Propagation.Local.Whole
import Curvature.Bootstrap.FirstLoss

/-!
# Propagation on a prescribed closed interval

Lemma 1.29 (`st:fe001-1:propagation`). An arbitrary higher choice
is applied only to closed prefixes where the order under consideration
is already known finite. Lower semicontinuity and the translated
restart lemma rule out a first loss, including at the upper time face.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Main
open Harmonic (X)
open Temporal (Leaf)
local notation "S₃" => 𝓘(ℝ,X)
universe u v w z a b

variable {L : LowRecord.{u,0,0,z,a,b}}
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
    {b₁ : ℝ} {m : ℕ}

theorem HigherChoice.propagation (H : HigherChoice L)
    (he : D.AsymptoticallyFlat) (hp : D.P 0 ≤ ENNReal.ofReal L.M)
    (hv : ENNReal.ofReal L.v ≤ volumeRadius D.metric 1)
    (hb : b₁ ∈ Ioc (0:ℝ) L.T₀) (hJ : J.carrier = Icc 0 b₁)
    (hd : d.Smooth) (ha : d.Admissible) (hm : 1 ≤ m) (hi : D.P m < ⊤) :
    (⨆ s : J, d.H s m) ≤ ENNReal.ofReal (H.A m) * D.P m := by
  let e (u : Icc (0:ℝ) b₁) : J := ⟨u.val,hJ.ge u.property⟩
  let top := e ⟨b₁,right_mem_Icc.mpr hb.1.le⟩
  let f (u : Icc (0:ℝ) b₁) := d.H (e u) m
  let B := ENNReal.ofReal (H.A m) * D.P m
  have hB : B < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hi
  have low := L.whole_low d he hp hv hb hJ hd ha
  have start : ∃ a ∈ Ioc (0:ℝ) b₁, windowSup f 0 a < ⊤ := by
    obtain ⟨a,ha',hh⟩ := d.local_observer_finite hd ha he hm hi (b := top) hb.1
      L.C_ge (fun u _ => low u)
    exact ⟨a,ha',lt_of_le_of_lt (windowSup_le_iff.mpr fun u hu =>
      le_iSup_of_le (e u) (le_iSup (fun _ : (e u).val ∈ Icc 0 a => d.H (e u) m) hu)) hh⟩
  have improve (a : ℝ) (ha' : a ∈ Ioc (0:ℝ) b₁) (hf : windowSup f 0 a < ⊤)
      (u : Icc (0:ℝ) b₁) (hu : u.val ∈ Icc 0 a) : f u ≤ B := by
    let x := e ⟨a,ha'.1.le,ha'.2⟩
    have hfin (s : J) (hs : s ≤ x) : d.H s m < ⊤ := by
      let v : Icc (0:ℝ) b₁ := ⟨s.val,hJ.le s.property⟩
      exact lt_of_le_of_lt (windowSup_le_iff.mp (le_refl (windowSup f 0 a)) v
        ⟨v.property.1,hs⟩) hf
    exact H.finite_improvement d he hp hv hm hi hd ha x
      ⟨ha'.1,ha'.2.trans hb.2⟩ hfin (e u) hu.2
  have lower (v : ℕ → Icc (0:ℝ) b₁) (u : Icc (0:ℝ) b₁)
      (ht : Tendsto v atTop (𝓝 u)) : f u ≤ liminf (f ∘ v) atTop := by
    have hc : Continuous e := continuous_subtype_val.subtype_mk _
    exact d.H_liminf m ((hc.tendsto u).comp ht)
  have restart (u : Icc (0:ℝ) b₁) (_ : 0 < u.val) (hu : u.val < b₁) (h : f u ≤ B) :
      ∃ r ∈ Ioc (0:ℝ) (b₁-u.val), windowSup f u.val (u.val+r) < ⊤ := by
    obtain ⟨r,hr,hh⟩ := d.restart_finite hd ha hm L.C_ge low (e u) top hu (h.trans_lt hB)
    exact ⟨r,hr,lt_of_le_of_lt (windowSup_le_iff.mpr fun v hv =>
      le_iSup_of_le (e v) (le_iSup (fun _ : (e v).val ∈ Icc u.val (u.val+r) => d.H (e v) m) hv)) hh⟩
  have hh := firstLoss hb.1 f hB start improve lower restart
  exact iSup_le fun s => (le_iSup f ⟨s.val,hJ.le s.property⟩).trans hh

end Curvature.Main
