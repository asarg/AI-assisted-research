import LogstarSquare.NormalizerPhysical

/-! Exact literal kind completeness for all 86 apparatus tile IDs. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace LogstarSquare.ColumnPhase

theorem normalizer_kind_of_range {t : Nat} (hlo : 1463 ≤ t) (hhi : t < 1515) :
    ∃ k : NormalizerGeometry.Kind, t = NormalizerGeometry.tileId k := by
  have h : t = 1463 ∨ t = 1464 ∨ t = 1465 ∨ t = 1466 ∨ t = 1467 ∨ t = 1468 ∨ t = 1469 ∨ t = 1470 ∨ t = 1471 ∨ t = 1472 ∨ t = 1473 ∨ t = 1474 ∨ t = 1475 ∨ t = 1476 ∨ t = 1477 ∨ t = 1478 ∨ t = 1479 ∨ t = 1480 ∨ t = 1481 ∨ t = 1482 ∨ t = 1483 ∨ t = 1484 ∨ t = 1485 ∨ t = 1486 ∨ t = 1487 ∨ t = 1488 ∨ t = 1489 ∨ t = 1490 ∨ t = 1491 ∨ t = 1492 ∨ t = 1493 ∨ t = 1494 ∨ t = 1495 ∨ t = 1496 ∨ t = 1497 ∨ t = 1498 ∨ t = 1499 ∨ t = 1500 ∨ t = 1501 ∨ t = 1502 ∨ t = 1503 ∨ t = 1504 ∨ t = 1505 ∨ t = 1506 ∨ t = 1507 ∨ t = 1508 ∨ t = 1509 ∨ t = 1510 ∨ t = 1511 ∨ t = 1512 ∨ t = 1513 ∨ t = 1514 := by omega
  rcases h with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  · exact ⟨.f_nw_l, rfl⟩
  · exact ⟨.f_nw_u, rfl⟩
  · exact ⟨.f_nw_r, rfl⟩
  · exact ⟨.f_header_payload, rfl⟩
  · exact ⟨.f_header_0, rfl⟩
  · exact ⟨.f_header_1, rfl⟩
  · exact ⟨.f_header_end_left, rfl⟩
  · exact ⟨.f_header_end_right, rfl⟩
  · exact ⟨.f_left_0, rfl⟩
  · exact ⟨.f_left_1, rfl⟩
  · exact ⟨.f_left_2, rfl⟩
  · exact ⟨.f_left_3, rfl⟩
  · exact ⟨.f_left_4, rfl⟩
  · exact ⟨.f_left_5, rfl⟩
  · exact ⟨.f_left_bottom, rfl⟩
  · exact ⟨.f_fill_start_0, rfl⟩
  · exact ⟨.f_fill_start_1, rfl⟩
  · exact ⟨.f_fill_start_2, rfl⟩
  · exact ⟨.f_fill_2, rfl⟩
  · exact ⟨.f_fill_3, rfl⟩
  · exact ⟨.f_fill_start_0_root, rfl⟩
  · exact ⟨.f_fill_2_root, rfl⟩
  · exact ⟨.f_fill_3_root, rfl⟩
  · exact ⟨.r_nw_l, rfl⟩
  · exact ⟨.r_nw_u, rfl⟩
  · exact ⟨.r_nw_r, rfl⟩
  · exact ⟨.r_header_payload, rfl⟩
  · exact ⟨.r_header_0, rfl⟩
  · exact ⟨.r_header_1, rfl⟩
  · exact ⟨.r_header_end_left, rfl⟩
  · exact ⟨.r_header_end_right, rfl⟩
  · exact ⟨.r_left_0, rfl⟩
  · exact ⟨.r_left_1, rfl⟩
  · exact ⟨.r_left_2, rfl⟩
  · exact ⟨.r_left_3, rfl⟩
  · exact ⟨.r_left_4, rfl⟩
  · exact ⟨.r_left_5, rfl⟩
  · exact ⟨.r_left_bottom, rfl⟩
  · exact ⟨.r_fill_start_0, rfl⟩
  · exact ⟨.r_fill_start_1, rfl⟩
  · exact ⟨.r_fill_start_2, rfl⟩
  · exact ⟨.r_fill_2, rfl⟩
  · exact ⟨.r_fill_3, rfl⟩
  · exact ⟨.r_fill_start_0_root, rfl⟩
  · exact ⟨.r_fill_2_root, rfl⟩
  · exact ⟨.r_fill_3_root, rfl⟩
  · exact ⟨.detector_f, rfl⟩
  · exact ⟨.detector_r, rfl⟩
  · exact ⟨.post_left, rfl⟩
  · exact ⟨.post_left_end, rfl⟩
  · exact ⟨.post_right, rfl⟩
  · exact ⟨.post_right_end, rfl⟩

theorem finisher_kind_of_range {t : Nat} (hlo : 1515 ≤ t) (hhi : t < 1549) :
    ∃ k : FinisherGeometry.Kind, t = FinisherGeometry.tileId k := by
  have h : t = 1515 ∨ t = 1516 ∨ t = 1517 ∨ t = 1518 ∨ t = 1519 ∨ t = 1520 ∨ t = 1521 ∨ t = 1522 ∨ t = 1523 ∨ t = 1524 ∨ t = 1525 ∨ t = 1526 ∨ t = 1527 ∨ t = 1528 ∨ t = 1529 ∨ t = 1530 ∨ t = 1531 ∨ t = 1532 ∨ t = 1533 ∨ t = 1534 ∨ t = 1535 ∨ t = 1536 ∨ t = 1537 ∨ t = 1538 ∨ t = 1539 ∨ t = 1540 ∨ t = 1541 ∨ t = 1542 ∨ t = 1543 ∨ t = 1544 ∨ t = 1545 ∨ t = 1546 ∨ t = 1547 ∨ t = 1548 := by omega
  rcases h with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  · exact ⟨.eNormalTop, rfl⟩
  · exact ⟨.eNormalLow, rfl⟩
  · exact ⟨.eTerminalTop, rfl⟩
  · exact ⟨.eTerminalLow, rfl⟩
  · exact ⟨.eEndpoint, rfl⟩
  · exact ⟨.eColumn, rfl⟩
  · exact ⟨.eBottom, rfl⟩
  · exact ⟨.nNormalRight, rfl⟩
  · exact ⟨.nNormalLeft, rfl⟩
  · exact ⟨.nTerminalRight, rfl⟩
  · exact ⟨.nTerminalLeft, rfl⟩
  · exact ⟨.nEndpoint, rfl⟩
  · exact ⟨.nRow, rfl⟩
  · exact ⟨.nLeft, rfl⟩
  · exact ⟨.fill, rfl⟩
  · exact ⟨.eastBoundary, rfl⟩
  · exact ⟨.northBoundary, rfl⟩
  · exact ⟨.innerNE, rfl⟩
  · exact ⟨.frameNENorthAdj, rfl⟩
  · exact ⟨.frameNECorner, rfl⟩
  · exact ⟨.frameNEEastAdj, rfl⟩
  · exact ⟨.frameEast, rfl⟩
  · exact ⟨.frameEastEnd, rfl⟩
  · exact ⟨.frameSECorner, rfl⟩
  · exact ⟨.frameSESouthAdj, rfl⟩
  · exact ⟨.frameSouth, rfl⟩
  · exact ⟨.frameSouthEnd, rfl⟩
  · exact ⟨.frameSWCorner, rfl⟩
  · exact ⟨.frameSWWestAdj, rfl⟩
  · exact ⟨.frameWest, rfl⟩
  · exact ⟨.frameWestEnd, rfl⟩
  · exact ⟨.frameNWCorner, rfl⟩
  · exact ⟨.frameNWNorthAdj, rfl⟩
  · exact ⟨.frameNorth, rfl⟩

theorem late_kind_of_range {t : Nat} (hlo : 1509 ≤ t) (hhi : t < 1549) :
    (∃ k : NormalizerGeometry.Kind, 1509 ≤ NormalizerGeometry.tileId k ∧ t = NormalizerGeometry.tileId k) ∨
      (∃ k : FinisherGeometry.Kind, t = FinisherGeometry.tileId k) := by
  by_cases h : t < 1515
  · obtain ⟨k, ht⟩ := normalizer_kind_of_range (by omega) h
    exact Or.inl ⟨k, by omega, ht⟩
  · exact Or.inr (finisher_kind_of_range (by omega) hhi)

end LogstarSquare.ColumnPhase

