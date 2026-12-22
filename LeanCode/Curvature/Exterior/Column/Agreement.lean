import Curvature.Exterior.Column.Agreement.Local

/-!
# Agreement along every common vertical column

Step 3 of `st:fd094-1:comparison`. The pullback representatives at
any fixed time work on a small relative interval. The first-jet
equation along each segment propagates equality in either direction
there. Connectedness carries this agreement from zero through the
included upper endpoint.
-/

open Filter Metric Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Exterior.Column

open Einstein (X SpatialVector point spacePart)
open Einstein.BottomConstraints (Data domain mem_domain)
open Registration.SegmentJet (line equal_on_segment)

variable {f : Fields} {τ : ℝ} {G : X → Chart.Form X} {V : Set X}
    {U U' : Set SpatialVector} {F F' : X → X}

private theorem vertical_line (x : SpatialVector) (a b s : ℝ) :
    line (point a x) (point b x - point a x) s = point (a + s • (b-a)) x := by
  ext i
  cases i using Fin.cases <;> simp [line]

variable (d : Data f.S univ f.n f.g) (ho : IsOpen U) (ho' : IsOpen U')
    (hm : Chart.IsMetricOn G V) (ht : target τ ⊆ V) (h : Piece f U G τ F)
    (h' : Piece f U' G τ F')

include d ho ho' hm ht h h'

private theorem vertical_step {x : SpatialVector} (hx : x ∈ U ∩ U') {t : ℝ}
    (hr : t ∈ Icc 0 f.S) :
    ∀ᶠ s in 𝓝[Icc 0 f.S] t,
      JetAgreement f U U' F F' (point t x) ↔ JetAgreement f U U' F F' (point s x) := by
  obtain ⟨A,ha⟩ := d.extension (mem_domain.mpr ⟨hr,mem_univ x⟩)
  obtain ⟨φ,W,hw,hs,P,he,hd⟩ := h.pullback d ho hm ht (mem_domain.mpr ⟨hr,hx.1⟩) A ha
  obtain ⟨ψ,W',hw',hs',P',he',hd'⟩ := h'.pullback d ho' hm ht (mem_domain.mpr ⟨hr,hx.2⟩) A ha
  have hc : Continuous (fun r => point r x) :=
    Einstein.spacetime.continuous.comp (continuous_id.prodMk continuous_const)
  obtain ⟨ε,hε,hb⟩ := Metric.isOpen_iff.mp
    ((P.source.isOpen.inter P'.source.isOpen).preimage hc) t ⟨hw,hw'⟩
  let I := Icc 0 f.S ∩ ball t ε
  have hi : Convex ℝ I := (convex_Icc 0 f.S).inter (convex_ball t ε)
  have mem (r) (hI : r ∈ I) :
      point r x ∈ (domain f.S U ∩ W) ∩ (domain f.S U' ∩ W') :=
    ⟨⟨mem_domain.mpr ⟨hI.1,hx.1⟩,(hb hI.2).1⟩,
      ⟨mem_domain.mpr ⟨hI.1,hx.2⟩,(hb hI.2).2⟩⟩
  have step (a) (ha : a ∈ I) (b) (hB : b ∈ I)
      (H : JetAgreement f U U' F F' (point a x)) :
      JetAgreement f U U' F F' (point b x) := by
    have hl (s) (h₁ : s ∈ Icc (0:ℝ) 1) :
        line (point a x) (point b x - point a x) s ∈
          (domain f.S U ∩ W) ∩ (domain f.S U' ∩ W') := by
      rw [vertical_line]
      exact mem _ (hi.add_smul_sub_mem ha hB h₁)
    have h₀ := (he (mem a ha).1).trans (H.1.trans (he' (mem a ha).2).symm)
    have h₁ := (hd (mem a ha).1).trans (H.2.trans (hd' (mem a ha).2).symm)
    have h₂ := equal_on_segment A.metric P P' (inter_subset_right.trans hs)
      (inter_subset_right.trans hs') hl h₀ h₁
    rw [add_sub_cancel,he (mem b hB).1,he' (mem b hB).2,hd (mem b hB).1,
      hd' (mem b hB).2] at h₂
    exact h₂
  have hi₀ : t ∈ I := ⟨hr,mem_ball_self hε⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds t hε)]
    with s hI hball
  exact ⟨step t hi₀ s ⟨hI,hball⟩,step s ⟨hI,hball⟩ t hi₀⟩

theorem agreement_jet {x : SpatialVector} (hx : x ∈ U ∩ U') {t : ℝ}
    (hr : t ∈ Icc 0 f.S) : JetAgreement f U U' F F' (point t x) := by
  let H := fun s => JetAgreement f U U' F F' (point s x)
  have he := isPreconnected_Icc.induction₂ (fun r s => H r ↔ H s)
    (fun _ hu => vertical_step d ho ho' hm ht h h' hx hu)
    (fun _ _ _ _ _ _ h₁ h₂ => h₁.trans h₂) (fun _ _ _ _ h₁ => h₁.symm)
    (left_mem_Icc.mpr d.duration.le) hr
  exact he.mp (bottom_jet d ho ho' h h' hx)

/-- Local comparison maps agree on the whole overlap, including both caps. -/
theorem agreement : EqOn F F' (domain f.S (U ∩ U')) := by
  intro z hz
  have he := (agreement_jet d ho ho' hm ht h h' hz.2 hz.1).1
  rwa [Einstein.point_spacePart] at he

end Curvature.Exterior.Column
